/-
Context (true and complete): formal proofs of lemmas in pure mathematics (Hodge theory of
square-integrable harmonic forms on the moduli spaces of monopoles, Sen's conjecture).
Nothing here concerns cryptography, code-breaking or security.

Paper: papers/sen, **Lemma 5.13 (telescoping)**.

`r x` stands for `|Z|(x)`, the coarse position; `r` is not continuous, but near every point it changes at
most by a constant `Cr` ("`Z` jumps by at most `C`"), and `t₀ ≥ 100 Cr` ("`t₀` is a large number").
-/
import LeanCore.Forms

set_option linter.unusedSectionVars false

namespace LeanCore

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {μ : Measure X}

/-- `A(a,b;s) = int {a s < |Z| < b s}` -/
def Ann (r : X → ℝ) (a b s : ℝ) : Set X := interior {x | a * s < r x ∧ r x < b * s}

theorem mem_Ann {r : X → ℝ} {a b s : ℝ} {x : X} :
    x ∈ Ann r a b s ↔ ∀ᶠ y in 𝓝 x, a * s < r y ∧ r y < b * s := by
  rw [Ann, mem_interior_iff_mem_nhds]; rfl

theorem Ann_sub {r : X → ℝ} {a b s : ℝ} {x : X} (h : x ∈ Ann r a b s) : a * s < r x ∧ r x < b * s :=
  interior_subset h

namespace Telescope

/-- `t_i = 2^i t₀` -/
def t (t₀ : ℝ) (i : ℕ) : ℝ := 2 ^ i * t₀

theorem t_pos {t₀ : ℝ} (h : 0 < t₀) (i : ℕ) : 0 < t t₀ i := by unfold t; positivity
theorem t_succ (t₀ : ℝ) (i : ℕ) : t t₀ (i + 1) = 2 * t t₀ i := by unfold t; ring
theorem t_zero (t₀ : ℝ) : t t₀ 0 = t₀ := by simp [t]
theorem t_mono {t₀ : ℝ} (h : 0 < t₀) {i j : ℕ} (hij : i ≤ j) : t t₀ i ≤ t t₀ j := by
  unfold t; gcongr; norm_num
theorem t_ge {t₀ : ℝ} (h : 0 < t₀) (i : ℕ) : t₀ ≤ t t₀ i := by
  simpa [t_zero] using t_mono h (Nat.zero_le i)

/-- the index `j` with `a t_j ≤ ρ < a t_{j+1}`, and `0` if `ρ < a t₀` -/
noncomputable def idx (t₀ a ρ : ℝ) : ℕ := Nat.log 2 ⌊ρ / (a * t₀)⌋₊

theorem le_idx {t₀ a ρ : ℝ} (h0 : 0 < t₀) (ha : 0 < a) {j : ℕ} (h : a * t t₀ j ≤ ρ) :
    j ≤ idx t₀ a ρ := by
  have h1 : ((2 ^ j : ℕ) : ℝ) ≤ ρ / (a * t₀) := by
    rw [le_div_iff₀ (by positivity)]
    push_cast; unfold t at h; linarith
  have h2 : 2 ^ j ≤ ⌊ρ / (a * t₀)⌋₊ := Nat.le_floor h1
  exact Nat.le_log_of_pow_le (by norm_num) h2

theorem idx_le {t₀ a ρ : ℝ} (h0 : 0 < t₀) (ha : 0 < a) {j : ℕ} (h : ρ < a * t t₀ (j + 1)) :
    idx t₀ a ρ ≤ j := by
  have h1 : ρ / (a * t₀) < ((2 ^ (j + 1) : ℕ) : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    push_cast; unfold t at h; linarith
  have h2 : ⌊ρ / (a * t₀)⌋₊ < 2 ^ (j + 1) := (Nat.floor_lt' (by positivity)).mpr h1
  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow' (by omega) h2)

theorem idx_eq {t₀ a ρ : ℝ} (h0 : 0 < t₀) (ha : 0 < a) {j : ℕ} (h : a * t t₀ j ≤ ρ)
    (h' : ρ < a * t t₀ (j + 1)) : idx t₀ a ρ = j :=
  le_antisymm (idx_le h0 ha h') (le_idx h0 ha h)

theorem idx_ge {t₀ a ρ : ℝ} (h0 : 0 < t₀) (ha : 0 < a) (h : a * t₀ ≤ ρ) :
    a * t t₀ (idx t₀ a ρ) ≤ ρ ∧ ρ < a * t t₀ (idx t₀ a ρ + 1) := by
  have hq : 1 ≤ ρ / (a * t₀) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hf : ⌊ρ / (a * t₀)⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊ρ / (a * t₀)⌋₊ := Nat.le_floor (by exact_mod_cast hq)
    omega
  constructor
  · have h1 : 2 ^ idx t₀ a ρ ≤ ⌊ρ / (a * t₀)⌋₊ := Nat.pow_log_le_self 2 hf
    have h2 : ((2 ^ idx t₀ a ρ : ℕ) : ℝ) ≤ ρ / (a * t₀) :=
      (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith))
    rw [le_div_iff₀ (by positivity)] at h2
    push_cast at h2; unfold t; linarith
  · have h1 : ⌊ρ / (a * t₀)⌋₊ < 2 ^ (idx t₀ a ρ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : ρ / (a * t₀) < ((2 ^ (idx t₀ a ρ + 1) : ℕ) : ℝ) := by
      refine (Nat.lt_floor_add_one _).trans_le ?_
      exact_mod_cast h1
    rw [div_lt_iff₀ (by positivity)] at h2
    push_cast at h2; unfold t; linarith

variable (W : FormCalculus 𝕜 μ F) (r : X → ℝ) (t₀ : ℝ) (I : ℕ∞) (e z : ℕ → X → F) (χ : ℕ → X → ℝ)

/-- `d(χ_i z_i) = dχ_i ∧ z_i + χ_i (e_i - e_{i+1})` -/
noncomputable def w (i : ℕ) (x : X) : F :=
  W.wdg (χ i) x (z i x) + ((χ i x : ℝ) : 𝕜) • (e i x - e (i + 1) x)

open Classical in
/-- the index used at the point `x`: `idx`, but at most `I` -/
noncomputable def mm (x : X) : ℕ := if ((idx t₀ 1.25 (r x) : ℕ) : ℕ∞) ≤ I then idx t₀ 1.25 (r x) else I.toNat

open Classical in
/-- the form `e` of Lemma 5.13 -/
noncomputable def eh (x : X) : F :=
  e (mm r t₀ I x) x - if ((mm r t₀ I x : ℕ) : ℕ∞) < I then w W e z χ (mm r t₀ I x) x else 0

/-- `O_i' = A(√2, 2√2; t_i)` -/
noncomputable def Oi (i : ℕ) : Set X := Ann r (√2) (2 * √2) (t t₀ i)
/-- `A_i' = A(1/2, 4; t_i)` -/
noncomputable def Ai (i : ℕ) : Set X := Ann r (1 / 2) 4 (t t₀ i)

variable {W r t₀ I e z χ}

/-- the hypotheses on the functions `χ_i` (they exist by Lemma 5.12) -/
structure CutOffs (W : FormCalculus 𝕜 μ F) (r : X → ℝ) (t₀ : ℝ) (χ : ℕ → X → ℝ) (C : ℝ) : Prop where
  lip : ∀ i, χ i ∈ W.lip
  mem : ∀ i x, χ i x ∈ Icc (0 : ℝ) 1
  zero : ∀ i x, r x ≤ 1.6 * t t₀ i → χ i x = 0
  one : ∀ i x, 2.5 * t t₀ i ≤ r x → χ i x = 1
  slope : ∀ i x, W.slope (χ i) x ≤ C / t t₀ i

variable {Cχ : ℝ} (hχ : CutOffs W r t₀ χ Cχ) (h0 : 0 < t₀)
include hχ

theorem w_zero {i : ℕ} {x : X} (h : r x ≤ 1.6 * t t₀ i) : w W e z χ i x = 0 := by
  have h1 := hχ.zero i x h
  have h2 : W.wdg (χ i) x = 0 := W.wdg_extr (hχ.lip i) x
    (Or.inl (Eventually.of_forall fun y => by rw [h1]; exact (hχ.mem i y).1))
  simp [w, h1, h2]

theorem w_one {i : ℕ} {x : X} (h : 2.5 * t t₀ i ≤ r x) : w W e z χ i x = e i x - e (i + 1) x := by
  have h1 := hχ.one i x h
  have h2 : W.wdg (χ i) x = 0 := W.wdg_extr (hχ.lip i) x
    (Or.inr (Eventually.of_forall fun y => by rw [h1]; exact (hχ.mem i y).2))
  simp [w, h1, h2]

include h0

theorem eh_first {x : X} (h : r x < 1.6 * t₀) : eh W r t₀ I e z χ x = e 0 x := by
  have h1 : idx t₀ 1.25 (r x) = 0 := by
    have : idx t₀ 1.25 (r x) ≤ 0 :=
      idx_le h0 (by norm_num) (by rw [t_succ, t_zero]; nlinarith)
    omega
  have h2 : mm r t₀ I x = 0 := by simp [mm, h1]
  rw [eh, h2]
  split_ifs
  · rw [w_zero hχ (by rw [t_zero]; exact h.le), sub_zero]
  · rw [sub_zero]

theorem eh_last {i : ℕ} (hi : (i : ℕ∞) = I) {x : X} (h : 1.25 * t t₀ i ≤ r x) :
    eh W r t₀ I e z χ x = e i x := by
  have h1 := le_idx h0 (by norm_num) h
  have h2 : mm r t₀ I x = i := by
    unfold mm
    split_ifs with h3
    · rw [← hi, Nat.cast_le] at h3; omega
    · rw [← hi]; simp
  rw [eh, h2, ite_eq_right (by rw [hi]; exact lt_irrefl _), sub_zero]

theorem eh_mid {i : ℕ} (hi : (i : ℕ∞) < I) {x : X} (h : 1.25 * t t₀ i ≤ r x)
    (h' : r x < 1.6 * t t₀ (i + 1)) : eh W r t₀ I e z χ x = e i x - w W e z χ i x := by
  have ti := t_pos h0 i
  by_cases h2 : r x < 2.5 * t t₀ i
  · have h1 : idx t₀ 1.25 (r x) = i :=
      idx_eq h0 (by norm_num) h (by rw [t_succ]; linarith)
    have h3 : mm r t₀ I x = i := by simp [mm, h1, hi.le]
    rw [eh, h3, ite_eq_left hi]
  · have h2 : 2.5 * t t₀ i ≤ r x := not_lt.mp h2
    have h4 : 1.25 * t t₀ (i + 1) ≤ r x := by rw [t_succ]; linarith
    have hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ I := by
      push_cast; exact Order.add_one_le_of_lt hi
    rw [w_one hχ h2, sub_sub_cancel]
    rcases hi1.eq_or_lt with h5 | h5
    · exact eh_last hχ h0 h5 h4
    · have h1 : idx t₀ 1.25 (r x) = i + 1 :=
        idx_eq h0 (by norm_num) h4 (by rw [t_succ t₀ (i + 1)]; have := t_pos h0 (i + 1); linarith)
      have h3 : mm r t₀ I x = i + 1 := by
        unfold mm; rw [h1, ite_eq_left h5.le]
      rw [eh, h3, ite_eq_left h5, w_zero hχ h'.le, sub_zero]

theorem eh_ann {i : ℕ} (hi : (i : ℕ∞) ≤ I) {x : X} (h : 1.25 * t t₀ i ≤ r x)
    (h' : r x ≤ 1.6 * t t₀ i) : eh W r t₀ I e z χ x = e i x := by
  have ti := t_pos h0 i
  rcases hi.eq_or_lt with h1 | h1
  · exact eh_last hχ h0 h1 h
  · rw [eh_mid hχ h0 h1 h (by rw [t_succ]; linarith), w_zero hχ h', sub_zero]

/-- the open subset of `A_j'` where `e = e_j` -/
noncomputable def Qi (W : FormCalculus 𝕜 μ F) (r : X → ℝ) (t₀ : ℝ) (I : ℕ∞) (e z : ℕ → X → F) (χ : ℕ → X → ℝ)
    (j : ℕ) : Set X := Ai r t₀ j ∩ interior {y | eh W r t₀ I e z χ y = e j y}

/-- **the sets cover** -/
theorem cover {Cr : ℝ} (hCr : 100 * Cr ≤ t₀) (hr : ∀ x, ∀ᶠ y in 𝓝 x, |r y - r x| ≤ Cr)
    {i : ℕ} (hi : (i : ℕ∞) ≤ I) {x : X} (hx : x ∈ Ai r t₀ i) :
    ∃ j, i ≤ j + 2 ∧ j ≤ i + 2 ∧
      (((j : ℕ∞) < I ∧ x ∈ Oi r t₀ j) ∨ ((j : ℕ∞) ≤ I ∧ x ∈ Qi W r t₀ I e z χ j)) := by
  have hx' := mem_Ann.mp hx
  obtain ⟨hx1, hx2⟩ := Ann_sub hx
  have ti := t_pos h0 i
  have near : ∀ᶠ y in 𝓝 x, |r y - r x| ≤ t₀ / 100 := (hr x).mono fun y hy => by linarith
  have pow_lt : ∀ {a b : ℕ} {c : ℕ}, t t₀ a < 2 ^ c * t t₀ b → a < b + c := by
    intro a b c h
    unfold t at h
    have h1 : (2 : ℝ) ^ a < 2 ^ (b + c) := by
      have : (2 : ℝ) ^ a * t₀ < 2 ^ (b + c) * t₀ := by rw [pow_add]; nlinarith
      exact lt_of_mul_lt_mul_right this h0.le
    exact (pow_lt_pow_iff_right₀ (by norm_num)).mp h1
  by_cases h1 : r x < 1.5 * t₀
  · -- the first piece
    refine ⟨0, ?_, by omega, Or.inr ⟨by simp, ?_, ?_⟩⟩
    · have : t t₀ i < 2 ^ 2 * t t₀ 0 := by rw [t_zero]; linarith
      have := pow_lt this; omega
    · refine mem_Ann.mpr ?_
      filter_upwards [hx', near] with y h2 h3
      have := t_ge h0 i
      rw [abs_le] at h3
      rw [t_zero]; constructor <;> linarith [h2.1, h3.2]
    · rw [mem_interior_iff_mem_nhds]
      filter_upwards [near] with y h3
      rw [abs_le] at h3
      exact eh_first hχ h0 (by linarith)
  · obtain ⟨h2, h3⟩ := idx_ge (a := 1.5) h0 (by norm_num) (not_lt.mp h1)
    set j := idx t₀ 1.5 (r x) with hj
    have tj := t_pos h0 j
    have tj0 := t_ge h0 j
    have hij : i ≤ j + 2 := by
      have : t t₀ i < 2 ^ 3 * t t₀ j := by rw [t_succ] at h3; linarith
      have := pow_lt this; omega
    have hji : j ≤ i + 1 := by
      have : t t₀ j < 2 ^ 2 * t t₀ i := by linarith
      have := pow_lt this; omega
    by_cases hjI : (j : ℕ∞) < I
    · by_cases h4 : r x < 2.7 * t t₀ j
      · refine ⟨j, hij, by omega, Or.inl ⟨hjI, mem_Ann.mpr ?_⟩⟩
        filter_upwards [near] with y h5
        rw [abs_le] at h5
        have s1 : √2 < 1.4143 := by
          rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have s2 : 1.41 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
        constructor <;> nlinarith
      · refine ⟨j + 1, by omega, by omega, Or.inr ⟨?_, mem_Ann.mpr ?_, ?_⟩⟩
        · push_cast; exact Order.add_one_le_of_lt hjI
        · filter_upwards [near] with y h5
          rw [abs_le] at h5
          rw [t_succ] at h3 ⊢
          constructor <;> linarith
        · rw [mem_interior_iff_mem_nhds]
          filter_upwards [near] with y h5
          rw [abs_le] at h5
          refine eh_ann hχ h0 ?_ ?_ ?_
          · push_cast; exact Order.add_one_le_of_lt hjI
          · rw [t_succ]; linarith
          · rw [t_succ] at h3 ⊢; linarith
    · -- the last piece: `I = n ≤ j`
      have hjI : I ≤ j := not_lt.mp hjI
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top j) hjI)
      have hnj : n ≤ j := by rw [← hn] at hjI; exact_mod_cast hjI
      have hin : i ≤ n := by rw [← hn] at hi; exact_mod_cast hi
      have tn := t_mono h0 hnj
      have tn' := t_mono h0 hin
      refine ⟨n, by omega, by omega, Or.inr ⟨hn.le, mem_Ann.mpr ?_, ?_⟩⟩
      · filter_upwards [near, hx'] with y h5 h6
        rw [abs_le] at h5
        constructor <;> linarith [h6.2]
      · rw [mem_interior_iff_mem_nhds]
        filter_upwards [near] with y h5
        rw [abs_le] at h5
        exact eh_last hχ h0 hn (by linarith)

/-- **Lemma 5.13 for the explicit form `eh`**: it is a primitive on the union of the `A_i'`, it is equal to
`e_i` at the points with `1.25 t_i ≤ r ≤ 1.6 t_i`, and it has the bound of `telescoping`. -/
theorem telescoping_eh (hCχ : 0 ≤ Cχ) {Cr : ℝ} (hCr : 100 * Cr ≤ t₀)
    (hr : ∀ x, ∀ᶠ y in 𝓝 x, |r y - r x| ≤ Cr) {θ : X → F}
    (he : ∀ i : ℕ, (i : ℕ∞) ≤ I → W.IsD (Ai r t₀ i) (e i) θ)
    (hz : ∀ i : ℕ, (i : ℕ∞) < I → W.IsD (Oi r t₀ i) (z i) (e i - e (i + 1))) :
    W.IsD (⋃ (i : ℕ) (_ : (i : ℕ∞) ≤ I), Ai r t₀ i) (eh W r t₀ I e z χ) θ ∧
      (∀ i : ℕ, (i : ℕ∞) ≤ I → ∀ x, 1.25 * t t₀ i ≤ r x → r x ≤ 1.6 * t t₀ i →
        eh W r t₀ I e z χ x = e i x) ∧
      ∀ i : ℕ, (i : ℕ∞) ≤ I → N2 μ (Ai r t₀ i) (eh W r t₀ I e z χ) ≤ ENNReal.ofReal (2 + Cχ) *
        ∑ j ∈ Finset.Icc (i - 2) (i + 2),
          ((if (j : ℕ∞) ≤ I then N2 μ (Ai r t₀ j) (e j) else 0) +
          if (j : ℕ∞) < I then N2 μ (Oi r t₀ j) (e j - e (j + 1))
            + ENNReal.ofReal (t t₀ j)⁻¹ * N2 μ (Oi r t₀ j) (z j) else 0) := by
  have s1 : √2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have s2 : 1.41 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have oO : ∀ j, IsOpen (Oi r t₀ j) := fun j => isOpen_interior
  have oA : ∀ j, IsOpen (Ai r t₀ j) := fun j => isOpen_interior
  have oQ : ∀ j, IsOpen (Qi W r t₀ I e z χ j) := fun j => (oA j).inter isOpen_interior
  have OA : ∀ j, Oi r t₀ j ⊆ Ai r t₀ j := by
    intro j
    refine interior_mono fun x hx => ?_
    have := t_pos h0 j
    obtain ⟨h1, h2⟩ := hx
    constructor <;> nlinarith
  -- `e = e_j - d(χ_j z_j)` on `O_j'`
  have onO : ∀ j : ℕ, (j : ℕ∞) < I → ∀ x ∈ Oi r t₀ j,
      eh W r t₀ I e z χ x = e j x - w W e z χ j x := by
    intro j hj x hx
    obtain ⟨h1, h2⟩ := Ann_sub hx
    have := t_pos h0 j
    exact eh_mid hχ h0 hj (by nlinarith) (by rw [t_succ]; nlinarith)
  have onQ : ∀ j, ∀ x ∈ Qi W r t₀ I e z χ j, eh W r t₀ I e z χ x = e j x := fun j x hx =>
    interior_subset hx.2
  have dO : ∀ j : ℕ, (j : ℕ∞) < I → W.IsD (Oi r t₀ j) (eh W r t₀ I e z χ) θ := by
    intro j hj
    have h1 := W.mono (he j hj.le) (oO j) (OA j)
    have h2 := W.dd (W.leibniz (hχ.lip j) (hz j hj))
    have h3 := W.add h1 (W.smul (-1) h2)
    refine W.congr h3 (Eventually.of_forall fun x hx => ?_) (Eventually.of_forall fun x _ => by simp)
    rw [onO j hj x hx]
    change e j x + (-1 : 𝕜) • w W e z χ j x = _
    rw [neg_one_smul, sub_eq_add_neg]
  have dQ : ∀ j : ℕ, (j : ℕ∞) ≤ I → W.IsD (Qi W r t₀ I e z χ j) (eh W r t₀ I e z χ) θ := by
    intro j hj
    exact W.congr (W.mono (he j hj) (oQ j) inter_subset_left)
      (Eventually.of_forall fun x hx => (onQ j x hx).symm) (Eventually.of_forall fun x _ => rfl)
  refine ⟨?_, fun i hi x h h' => eh_ann hχ h0 hi h h', fun i hi => ?_⟩
  · refine W.glue (isOpen_iUnion fun i => isOpen_iUnion fun _ => oA i) fun x hx => ?_
    simp only [mem_iUnion] at hx
    obtain ⟨i, hi, hx⟩ := hx
    obtain ⟨j, _, _, h1 | h1⟩ := cover hχ h0 hCr hr hi hx (e := e) (z := z)
    · exact ⟨_, oO j, h1.2, dO j h1.1⟩
    · exact ⟨_, oQ j, h1.2, dQ j h1.1⟩
  · set c := ENNReal.ofReal (2 + Cχ) with hc
    have c2 : (2 : ℝ≥0∞) ≤ c := by
      rw [hc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have c1 : (1 : ℝ≥0∞) ≤ c := le_trans (by norm_num) c2
    have cχ : ENNReal.ofReal Cχ ≤ c := ENNReal.ofReal_le_ofReal (by linarith)
    -- the two kinds of pieces
    set S : ℕ → Set X := fun j => (if (j : ℕ∞) < I then Oi r t₀ j else ∅) ∪
      (if (j : ℕ∞) ≤ I then Qi W r t₀ I e z χ j else ∅) with hS
    have hcov : Ai r t₀ i ⊆ ⋃ j ∈ Finset.Icc (i - 2) (i + 2), S j := by
      intro x hx
      obtain ⟨j, a1, a2, h1⟩ := cover hχ h0 hCr hr hi hx (e := e) (z := z)
      simp only [mem_iUnion]
      refine ⟨j, Finset.mem_Icc.mpr ⟨by omega, a2⟩, ?_⟩
      rcases h1 with h1 | h1
      · exact Or.inl (by rw [ite_eq_left h1.1]; exact h1.2)
      · exact Or.inr (by rw [ite_eq_left h1.1]; exact h1.2)
    refine (N2_mono hcov _).trans ((N2_biUnion_le _ _ _).trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hQ : N2 μ (if (j : ℕ∞) ≤ I then Qi W r t₀ I e z χ j else ∅) (eh W r t₀ I e z χ)
        ≤ if (j : ℕ∞) ≤ I then N2 μ (Ai r t₀ j) (e j) else 0 := by
      split_ifs with h
      · rw [N2_congr (g := e j) ((ae_restrict_iff' (oQ j).measurableSet).mpr
          (Eventually.of_forall (onQ j)))]
        exact N2_mono inter_subset_left _
      · exact (N2_empty _).le
    have hO : N2 μ (if (j : ℕ∞) < I then Oi r t₀ j else ∅) (eh W r t₀ I e z χ)
        ≤ (if (j : ℕ∞) ≤ I then N2 μ (Ai r t₀ j) (e j) else 0) +
          c * if (j : ℕ∞) < I then N2 μ (Oi r t₀ j) (e j - e (j + 1))
            + ENNReal.ofReal (t t₀ j)⁻¹ * N2 μ (Oi r t₀ j) (z j) else 0 := by
      split_ifs with h h' h'
      · have tj := t_pos h0 j
        rw [N2_congr (g := e j - w W e z χ j) ((ae_restrict_iff' (oO j).measurableSet).mpr
          (Eventually.of_forall (onO j h)))]
        refine (N2_sub_le _ _ _).trans (add_le_add (N2_mono (OA j) _) ?_)
        have e1 : w W e z χ j = (fun x => W.wdg (χ j) x (z j x))
            + fun x => ((χ j x : ℝ) : 𝕜) • (e j x - e (j + 1) x) := rfl
        rw [e1]
        refine (N2_add_le _ _ _).trans ?_
        rw [mul_add, add_comm]
        refine add_le_add ?_ ?_
        · -- `|χ (e_j - e_{j+1})| ≤ |d z_j|`
          by_cases htop : N2 μ (Oi r t₀ j) (e j - e (j + 1)) = ∞
          · rw [htop, ENNReal.mul_top (by positivity)]; exact le_top
          · have hm := aesm_of_N2 htop
            have h2 : N2 μ (Oi r t₀ j) (fun x => ((χ j x : ℝ) : 𝕜) • (e j x - e (j + 1) x))
                ≤ ENNReal.ofReal 1 * N2 μ (Oi r t₀ j) (e j - e (j + 1)) := by
              refine N2_le_of_bound ?_ (Eventually.of_forall fun x => ?_)
              · exact ((RCLike.measurable_ofReal.comp
                  (W.lip_cont (hχ.lip j)).measurable).aestronglyMeasurable).smul hm
              · rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hχ.mem j x).1]
                exact mul_le_mul_of_nonneg_right (hχ.mem j x).2 (norm_nonneg _)
            rw [ENNReal.ofReal_one] at h2
            exact h2.trans (by gcongr)
        · -- `|dχ_j ∧ z_j| ≤ (C/t_j) |z_j|`
          have ht : ENNReal.ofReal (t t₀ j)⁻¹ ≠ 0 := by
            rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
          by_cases htop : N2 μ (Oi r t₀ j) (z j) = ∞
          · rw [htop, ENNReal.mul_top ht, ENNReal.mul_top (by positivity)]; exact le_top
          · have hm := aesm_of_N2 htop
            have h2 : N2 μ (Oi r t₀ j) (fun x => W.wdg (χ j) x (z j x))
                ≤ ENNReal.ofReal (Cχ / t t₀ j) * N2 μ (Oi r t₀ j) (z j) := by
              refine N2_le_of_bound (W.wdg_meas (hχ.lip j) hm) (Eventually.of_forall fun x => ?_)
              exact (W.wdg_le (hχ.lip j) x _).trans (by gcongr; exact hχ.slope j x)
            rw [div_eq_mul_inv, ENNReal.ofReal_mul hCχ, mul_assoc] at h2
            exact h2.trans (by gcongr)
      · exact absurd h.le h'
      · rw [N2_empty]; exact zero_le
      · rw [N2_empty]; exact zero_le
    refine (N2_union_le _ _ _).trans ((add_le_add hO hQ).trans ?_)
    rw [mul_add]
    set P : ℝ≥0∞ := if (j : ℕ∞) ≤ I then N2 μ (Ai r t₀ j) (e j) else 0
    set R : ℝ≥0∞ := c * if (j : ℕ∞) < I then N2 μ (Oi r t₀ j) (e j - e (j + 1))
            + ENNReal.ofReal (t t₀ j)⁻¹ * N2 μ (Oi r t₀ j) (z j) else 0
    calc P + R + P = 2 * P + R := by ring
      _ ≤ c * P + R := by gcongr

/-- **Lemma 5.13 (telescoping).**  `0 ≤ I ≤ ∞`; `θ = d e_i` on `A_i'` for `i ≤ I`; `e_i - e_{i+1} = d z_i`
on `O_i'` for `i < I`.  Then there is `e` on `⋃_{i ≤ I} A_i'` with `θ = de`, and
`‖e‖_{A_i'} ≤ C Σ_{|j-i| ≤ 2} (‖e_j‖_{A_j'} + ‖d z_j‖_{O_j'} + t_j⁻¹ ‖z_j‖_{O_j'})`, `C = 2 + C_χ`; the
terms with `e_j` occur for `j ≤ I`, those with `z_j` for `j < I`. -/
theorem telescoping (hCχ : 0 ≤ Cχ) {Cr : ℝ} (hCr : 100 * Cr ≤ t₀)
    (hr : ∀ x, ∀ᶠ y in 𝓝 x, |r y - r x| ≤ Cr) {θ : X → F}
    (he : ∀ i : ℕ, (i : ℕ∞) ≤ I → W.IsD (Ai r t₀ i) (e i) θ)
    (hz : ∀ i : ℕ, (i : ℕ∞) < I → W.IsD (Oi r t₀ i) (z i) (e i - e (i + 1))) :
    ∃ ee : X → F, W.IsD (⋃ (i : ℕ) (_ : (i : ℕ∞) ≤ I), Ai r t₀ i) ee θ ∧
      ∀ i : ℕ, (i : ℕ∞) ≤ I → N2 μ (Ai r t₀ i) ee ≤ ENNReal.ofReal (2 + Cχ) *
        ∑ j ∈ Finset.Icc (i - 2) (i + 2),
          ((if (j : ℕ∞) ≤ I then N2 μ (Ai r t₀ j) (e j) else 0) +
          if (j : ℕ∞) < I then N2 μ (Oi r t₀ j) (e j - e (j + 1))
            + ENNReal.ofReal (t t₀ j)⁻¹ * N2 μ (Oi r t₀ j) (z j) else 0) :=
  let ⟨h1, _, h2⟩ := telescoping_eh hχ h0 hCχ hCr hr he hz
  ⟨_, h1, h2⟩

end Telescope

end LeanCore
