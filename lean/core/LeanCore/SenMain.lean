/-
Context (true and complete): formal proofs of lemmas in pure mathematics (Hodge theory of
square-integrable harmonic forms on the moduli spaces of monopoles, Sen's conjecture).
Nothing here concerns cryptography, code-breaking or security.

Paper: study/note-sen, **Theorem 1.1** (Sen's conjecture) deduced from Theorem 5.2 (b), Lemma 5.12 and
standard facts (Section 6 of the paper).

`X` is the manifold `Mc_k / T`, and the functions `X → F` are the forms with values in the flat unitary line
bundle for `l` (Section 2.3 of the paper): they correspond to the forms `α` on the universal cover with
`ζ* α = ζ^l α`.  `r = |Z|`.

What is assumed, each in the form in which the paper states it:
  * `Setting.jump`, `Setting.bounded`   the coarse position `Z` jumps by a bounded amount; `{|Z| < R}` is
    relatively compact (Lemma on `Z`)
  * `Setting.cut`                       Lemma 5.12, the cut-off functions
  * `Setting.complete`                  de Rham: on a complete manifold an `L²` form is harmonic if and only
    if it is closed and coclosed
  * `Setting.decomposition`             de Rham: a closed `L²` form is the sum of an `L²` harmonic form and
    of a limit of forms `du_n`, `u_n` with compact support
  * `Setting.duality`                   Poincaré duality: if a closed form `θ` is not exact there is a closed
    form `η` with compact support and `∫ θ ∧ η ≠ 0`; here `κ` is the star of `η̄`, up to a sign
  * `Thm52`                             Theorem 5.2 (b): the form `K` and the decomposition `θ = de + cK`
-/
import LeanCore.HodgeTools

set_option linter.unusedSectionVars false

namespace LeanCore

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {μ : Measure X}

namespace Sen

/-- `Mc_k(s) = int {|Z| < s}` -/
def Ball (r : X → ℝ) (s : ℝ) : Set X := interior {x | r x < s}

theorem isOpen_Ball (r : X → ℝ) (s : ℝ) : IsOpen (Ball r s) := isOpen_interior

theorem mem_Ball {r : X → ℝ} {s : ℝ} {x : X} : x ∈ Ball r s ↔ ∀ᶠ y in 𝓝 x, r y < s := by
  rw [Ball, mem_interior_iff_mem_nhds]; rfl

theorem Ball_mono {r : X → ℝ} {s s' : ℝ} (h : s ≤ s') : Ball r s ⊆ Ball r s' :=
  interior_mono fun x (hx : r x < s) => (hx.trans_le h : r x < s')

theorem lt_of_mem_Ball {r : X → ℝ} {s : ℝ} {x : X} (h : x ∈ Ball r s) : r x < s :=
  interior_subset h

/-- the standard facts and Lemma 5.12 -/
structure Setting (W : FormCalculus 𝕜 μ F) (Deg : ℕ → Submodule 𝕜 F) (r : X → ℝ)
    (Harmonic : (X → F) → Prop) : Prop where
  jump : ∃ Cr : ℝ, ∀ x, ∀ᶠ y in 𝓝 x, |r y - r x| ≤ Cr
  bounded : ∀ R, ∃ K, IsCompact K ∧ {x | r x < R} ⊆ K
  /-- Lemma 5.12 -/
  cut : ∀ a b : ℝ, 0 < a → a < b → ∃ C s₁ : ℝ, ∀ s ≥ s₁, ∃ χ ∈ W.lip, (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
    (∀ x, r x ≤ a * s → χ x = 0) ∧ (∀ x, b * s ≤ r x → χ x = 1) ∧ ∀ x, W.slope χ x ≤ C / s
  complete : ∀ α, MemLp α 2 μ → (Harmonic α ↔ W.IsD univ α 0 ∧ Coclosed W α)
  decomposition : ∀ q z, HasDeg μ Deg q z → MemLp z 2 μ → W.IsD univ z 0 →
    ∃ h, HasDeg μ Deg q h ∧ MemLp h 2 μ ∧ Harmonic h ∧ ∃ u du : ℕ → X → F,
      (∀ n, HasCompactSupport (u n) ∧ MemLp (u n) 2 μ ∧ MemLp (du n) 2 μ ∧ W.IsD univ (u n) (du n)) ∧
      Tendsto (fun n => N2 μ univ (z - h - du n)) atTop (𝓝 0)
  duality : ∀ q θ, HasDeg μ Deg q θ → LocL2On μ univ θ → W.IsD univ θ 0 → ¬ ExactOn W univ θ →
    ∃ κ, MemLp κ 2 μ ∧ HasCompactSupport κ ∧ Coclosed W κ ∧ ∫ x, ⟪κ x, θ x⟫_𝕜 ∂μ ≠ 0

/-- `d = 3 (g - 1)`, `g = gcd(k,l)` -/
def dNum (k : ℕ) (l : ℤ) : ℕ := 3 * (Int.gcd k l - 1)
/-- `a = 2 (k - g)`, `g = gcd(k,l)` -/
def aNum (k : ℕ) (l : ℤ) : ℕ := 2 * (k - Int.gcd k l)

/-- Theorem 5.2 (b) of the paper, for `(k,l)` -/
structure Thm52 (W : FormCalculus 𝕜 μ F) (Deg : ℕ → Submodule 𝕜 F) (r : X → ℝ) (k : ℕ) (l : ℤ)
    (K : X → F) (C s₀ : ℝ) : Prop where
  deg : HasDeg μ Deg (aNum k l) K
  closed : W.IsD univ K 0
  notExact : ¬ ExactOn W univ K
  norm : ∀ s ≥ s₀, N2 μ (Ball r s) K ≤ ENNReal.ofReal (C * s ^ ((dNum k l : ℝ) / 2))
  decomp : ∀ s ≥ s₀, ∀ q θ, (∀ᵐ x ∂μ.restrict (Ball r (2 * s)), θ x ∈ Deg q) →
    MemLp θ 2 (μ.restrict (Ball r (2 * s))) → W.IsD (Ball r (2 * s)) θ 0 →
    ∃ (e : X → F) (c : 𝕜), W.IsD (Ball r s) e (θ - c • K) ∧
      N2 μ (Ball r s) e ≤ ENNReal.ofReal (C * s) * N2 μ (Ball r (2 * s)) θ ∧
      ENNReal.ofReal (‖c‖ * s ^ ((dNum k l : ℝ) / 2))
        ≤ ENNReal.ofReal C * N2 μ (Ball r (2 * s)) θ ∧
      (q ≠ aNum k l → c = 0)
  compact : Int.gcd k l = 1 → HasCompactSupport K

variable {W : FormCalculus 𝕜 μ F} {Deg : ℕ → Submodule 𝕜 F} {r : X → ℝ}
  {Harmonic : (X → F) → Prop}

theorem bdd_on_compact (S : Setting W Deg r Harmonic) {K : Set X} (hK : IsCompact K) :
    ∃ R : ℝ, ∀ x ∈ K, r x ≤ R := by
  obtain ⟨Cr, hCr⟩ := S.jump
  refine hK.induction_on (p := fun T => ∃ R : ℝ, ∀ x ∈ T, r x ≤ R) ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨R, hR⟩; exact ⟨R, fun x hx => hR x (hst hx)⟩
  · rintro s t ⟨R, hR⟩ ⟨R', hR'⟩
    refine ⟨max R R', fun x hx => ?_⟩
    rcases hx with hx | hx
    · exact (hR x hx).trans (le_max_left _ _)
    · exact (hR' x hx).trans (le_max_right _ _)
  · intro x _
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (hCr x), r x + Cr, fun y hy => ?_⟩
    have hy : |r y - r x| ≤ Cr := hy
    linarith [(abs_le.mp hy).2]

/-- the cut-off functions which are used: `1` for `|Z| ≤ s/4`, with compact support in `Mc_k(s)` -/
theorem cutfun (S : Setting W Deg r Harmonic) : ∃ C s₁ : ℝ, 0 < C ∧ 0 < s₁ ∧ ∀ s ≥ s₁, ∃ χ ∈ W.lip,
    (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, r x ≤ s / 4 → χ x = 1) ∧ (∀ x, s / 2 ≤ r x → χ x = 0) ∧
    (∀ x, W.slope χ x ≤ C / s) ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ball r s := by
  obtain ⟨Cr, hCr⟩ := S.jump
  obtain ⟨C, s₁, h⟩ := S.cut (1 / 4) (1 / 2) (by norm_num) (by norm_num)
  refine ⟨max C 1, max (max s₁ 1) (8 * Cr + 1), by positivity, by positivity, fun s hs => ?_⟩
  have hs1 : s₁ ≤ s := (le_max_left _ _).trans ((le_max_left _ _).trans hs)
  have hs2 : 1 ≤ s := (le_max_right _ _).trans ((le_max_left _ _).trans hs)
  have hs3 : 8 * Cr + 1 ≤ s := (le_max_right _ _).trans hs
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := h s hs1
  have z : ∀ x, s / 2 ≤ r x → 1 - χ x = 0 := fun x hx => by rw [h4 x (by linarith)]; ring
  have hsup : tsupport (fun x => 1 - χ x) ⊆ Ball r s := by
    intro x hx
    obtain ⟨y, hy1, hy2⟩ := (mem_closure_iff_nhds.mp hx) _ (hCr x)
    have hy1 : |r y - r x| ≤ Cr := hy1
    have hy3 : r y < s / 2 := by
      by_contra h6; exact hy2 (z y (not_lt.mp h6))
    refine mem_Ball.mpr ((hCr x).mono fun u hu => ?_)
    rw [abs_le] at hu hy1
    linarith [hu.2, hy1.1]
  refine ⟨fun x => 1 - χ x, W.lip_compl h1, fun x => ?_, fun x hx => ?_, z, fun x => ?_, ?_, hsup⟩
  · have := h2 x; constructor <;> linarith [this.1, this.2]
  · change 1 - χ x = 1
    rw [h3 x (by linarith)]; ring
  · rw [W.slope_compl h1]
    exact (h5 x).trans (by gcongr; exact le_max_left _ _)
  · obtain ⟨K, hK, hK'⟩ := S.bounded s
    exact hK.of_isClosed_subset (isClosed_tsupport _) fun x hx => hK' (lt_of_mem_Ball (hsup hx))

theorem compact_sub_Ball (S : Setting W Deg r Harmonic) {K : Set X} (hK : IsCompact K) :
    ∃ R, ∀ s ≥ R, K ⊆ Ball r s := by
  obtain ⟨Cr, hCr⟩ := S.jump
  obtain ⟨R, hR⟩ := bdd_on_compact S hK
  refine ⟨R + Cr + 1, fun s hs x hx => mem_Ball.mpr ((hCr x).mono fun y hy => ?_)⟩
  linarith [(abs_le.mp hy).2, hR x hx]

section
variable {k : ℕ} {l : ℤ} {K : X → F} {C s₀ : ℝ}

/-- `α = d e_s + c K` on `Mc_k(s)` for all large `s`, with `‖e_s‖ ≤ C' s` -/
def Coef (W : FormCalculus 𝕜 μ F) (r : X → ℝ) (K : X → F) (α : X → F) (c : 𝕜) : Prop :=
  ∃ C' s₁ : ℝ, ∀ s ≥ s₁, ∃ e : X → F, W.IsD (Ball r s) e (α - c • K) ∧
    N2 μ (Ball r s) e ≤ ENNReal.ofReal (C' * s)

/-- **If `c = 0`, then `α = 0`** (Lemma 2.1) -/
theorem vanish (S : Setting W Deg r Harmonic) {α : X → F} (hα : MemLp α 2 μ) (hco : Coclosed W α)
    (h : Coef W r K α (0 : 𝕜)) : α =ᵐ[μ] 0 := by
  obtain ⟨C', s', h⟩ := h
  obtain ⟨C₁, s₁, hC₁, hs₁, hcut⟩ := cutfun S
  obtain ⟨Cr, hCr⟩ := S.jump
  set s : ℕ → ℝ := fun n => max s' s₁ + n with hs
  have b1 : ∀ n, s' ≤ s n := fun n =>
    (le_max_left _ _).trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have b2 : ∀ n, s₁ ≤ s n := fun n =>
    (le_max_right _ _).trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have pos : ∀ n, 0 < s n := fun n => hs₁.trans_le (b2 n)
  have slim : Tendsto s atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  choose χ x1 x2 x3 x4 x5 x6 x7 using fun n => hcut (s n) (b2 n)
  choose e e1 e2 using fun n => h (s n) (b1 n)
  set C := max C₁ C' with hC
  have hC0 : 0 < C := hC₁.trans_le (le_max_left _ _)
  refine criterion W hα hco hC0.le pos (χ := χ) x1 x6 x2 (fun x => ?_)
    (D := fun n => tsupport (χ n) ∩ {x | s n / 4 ≤ r x}) (fun n => inter_subset_left)
    (fun n x hx => ?_) (fun n x => (x5 n x).trans ?_) (U := fun n => Ball r (s n))
    (fun n => isOpen_Ball r _) x7 (e := e) (fun n => ?_) (fun n => ?_) (fun n => ?_) ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [slim.eventually_ge_atTop (4 * r x)] with n hn
    exact (x3 n x (by linarith)).symm
  · by_cases h1 : x ∈ tsupport (χ n)
    · have h2 : r x < s n / 4 := by
        by_contra h3; exact hx ⟨h1, not_lt.mp h3⟩
      exact wdg_of_one (x1 n) (x2 n) (x3 n x h2.le)
    · exact W.wdg_off (x1 n) h1
  · have := pos n
    gcongr; exact le_max_left _ _
  · have := e1 n
    rwa [zero_smul, sub_zero] at this
  · exact memLp_iff_N2.mpr
      (((N2_mono (x7 n) _).trans (e2 n)).trans_lt ENNReal.ofReal_lt_top)
  · refine (N2_mono (inter_subset_left.trans (x7 n)) _).trans ((e2 n).trans ?_)
    have := pos n
    exact ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_right _ _)
  · have h1 : Tendsto (fun n => N2 μ (Ball r (s n / 8))ᶜ α) atTop (𝓝 0) := by
      refine N2_tail hα (fun n => (isOpen_Ball r _).measurableSet.compl) fun x => ?_
      filter_upwards [slim.eventually_ge_atTop (8 * (r x + Cr + 1))] with n hn hx
      exact hx (mem_Ball.mpr ((hCr x).mono fun y hy => by linarith [(abs_le.mp hy).2]))
    have h2 : ∀ n, tsupport (χ n) ∩ {x | s n / 4 ≤ r x} ⊆ (Ball r (s n / 8))ᶜ := by
      intro n x hx hx'
      have h2 : s n / 4 ≤ r x := hx.2
      have h3 := lt_of_mem_Ball hx'
      linarith [pos n]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => N2_mono (h2 n) _

/-- `K` is in `L²_loc` -/
theorem locL2_K (S : Setting W Deg r Harmonic) (T : Thm52 W Deg r k l K C s₀) :
    LocL2On μ univ K := by
  intro K' hK' _
  obtain ⟨R, hR⟩ := compact_sub_Ball S hK'
  exact ((N2_mono (hR (max R s₀) (le_max_left _ _)) _).trans
    (T.norm _ (le_max_right _ _))).trans_lt ENNReal.ofReal_lt_top

/-- **`K` is not exact on `Mc_k(s)` for large `s`**; so `c` is determined by `α` -/
theorem uniq (S : Setting W Deg r Harmonic) (T : Thm52 W Deg r k l K C s₀) :
    ∃ s₂ : ℝ, ∀ s ≥ s₂, ∀ (e : X → F) (t : 𝕜), W.IsD (Ball r s) e (t • K) →
      N2 μ (Ball r s) e < ∞ → t = 0 := by
  obtain ⟨κ, k1, k2, k3, k4⟩ := S.duality _ K T.deg (locL2_K S T) T.closed T.notExact
  obtain ⟨C₁, s₁, hC₁, hs₁, hcut⟩ := cutfun S
  obtain ⟨R, hR⟩ := bdd_on_compact S k2
  refine ⟨max s₁ (4 * R), fun s hs e t he hen => ?_⟩
  have h1 : s₁ ≤ s := (le_max_left _ _).trans hs
  have h2 : 4 * R ≤ s := (le_max_right _ _).trans hs
  obtain ⟨χ, x1, x2, x3, x4, x5, x6, x7⟩ := hcut s h1
  have h3 := k3.pair_exact x1 x2 (div_pos hC₁ (hs₁.trans_le h1)) x5 x6 (fun x hx => x3 x (by
    have := hR x (subset_tsupport _ hx); linarith)) (isOpen_Ball r s) x7 he
    ((N2_mono x7 _).trans_lt hen) (by
      rw [N2_smul]
      exact ENNReal.mul_lt_top eNorm_lt_top (locL2_K S T _ x6 (subset_univ _)))
  have h4 : ∫ x, ⟪κ x, (t • K) x⟫_𝕜 ∂μ = t * ∫ x, ⟪κ x, K x⟫_𝕜 ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply, inner_smul_right]
  rw [h4] at h3
  exact (mul_eq_zero.mp h3).resolve_right k4

/-- **the coefficient of a closed `L²` form** -/
theorem exists_coef (S : Setting W Deg r Harmonic) (T : Thm52 W Deg r k l K C s₀) {q : ℕ}
    {α : X → F} (hq : HasDeg μ Deg q α) (hα : MemLp α 2 μ) (hcl : W.IsD univ α 0) :
    ∃ c : 𝕜, Coef W r K α c ∧ (q ≠ aNum k l → c = 0) ∧ (0 < dNum k l → c = 0) := by
  obtain ⟨s₂, hu⟩ := uniq S T
  set s₃ := max (max s₀ s₂) 1 with hs₃
  have t0 : ∀ s ≥ s₃, s₀ ≤ s := fun s hs => (le_max_left _ _).trans ((le_max_left _ _).trans hs)
  have t2 : ∀ s ≥ s₃, s₂ ≤ s := fun s hs => (le_max_right _ _).trans ((le_max_left _ _).trans hs)
  have t1 : ∀ s ≥ s₃, 1 ≤ s := fun s hs => (le_max_right _ _).trans hs
  have hfin := memLp_iff_N2_univ.mp hα
  set A : ℝ≥0∞ := N2 μ univ α with hA
  have dec : ∀ s ≥ s₃, ∃ (e : X → F) (c : 𝕜), W.IsD (Ball r s) e (α - c • K) ∧
      N2 μ (Ball r s) e ≤ ENNReal.ofReal (C * s) * A ∧
      ENNReal.ofReal (‖c‖ * s ^ ((dNum k l : ℝ) / 2)) ≤ ENNReal.ofReal C * A ∧
      (q ≠ aNum k l → c = 0) := by
    intro s hs
    obtain ⟨e, c, h1, h2, h3, h4⟩ := T.decomp s (t0 s hs) q α (ae_restrict_of_ae hq)
      (hα.restrict _) (W.mono hcl (isOpen_Ball r _) (subset_univ _))
    have hsub : N2 μ (Ball r (2 * s)) α ≤ A := N2_mono (subset_univ _) _
    exact ⟨e, c, h1, h2.trans (by gcongr), h3.trans (by gcongr), h4⟩
  obtain ⟨e₀, c, p1, p2, p3, p4⟩ := dec s₃ le_rfl
  have fin : ∀ s : ℝ, ENNReal.ofReal (C * s) * A < ∞ := fun s =>
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  -- `c` does not depend on `s`
  have same : ∀ s ≥ s₃, ∃ e : X → F, W.IsD (Ball r s) e (α - c • K) ∧
      N2 μ (Ball r s) e ≤ ENNReal.ofReal (C * s) * A ∧
      ENNReal.ofReal (‖c‖ * s ^ ((dNum k l : ℝ) / 2)) ≤ ENNReal.ofReal C * A := by
    intro s hs
    obtain ⟨e, c', h1, h2, h3, _⟩ := dec s hs
    have h4 : c' = c := by
      have h5 := W.add (W.mono h1 (isOpen_Ball r s₃) (Ball_mono hs)) (W.smul (-1) p1)
      have h6 : (α - c' • K) + (-1 : 𝕜) • (α - c • K) = (c - c') • K := by
        rw [neg_one_smul, sub_smul]; abel
      rw [h6] at h5
      have h7 : N2 μ (Ball r s₃) (e + (-1 : 𝕜) • e₀) < ∞ := by
        refine (N2_add_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
        · exact ((N2_mono (Ball_mono hs) _).trans h2).trans_lt (fin s)
        · rw [neg_one_smul, N2_neg]; exact p2.trans_lt (fin s₃)
      exact (sub_eq_zero.mp (hu s₃ (t2 _ le_rfl) _ _ h5 h7)).symm
    subst h4
    exact ⟨e, h1, h2, h3⟩
  refine ⟨c, ⟨C * A.toReal, s₃, fun s hs => ?_⟩, p4, fun hd => ?_⟩
  · obtain ⟨e, h1, h2, _⟩ := same s hs
    refine ⟨e, h1, h2.trans ?_⟩
    rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg,
      ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  · -- `|c| ≤ C s^{-d/2} ‖α‖ → 0`
    by_contra hc
    have hc : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hdp : (0 : ℝ) < (dNum k l : ℝ) / 2 := by positivity
    have lim : Tendsto (fun s : ℝ => ‖c‖ * s ^ ((dNum k l : ℝ) / 2)) atTop atTop :=
      (tendsto_rpow_atTop hdp).const_mul_atTop hc
    have hB : ENNReal.ofReal C * A ≠ ∞ := (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin).ne
    obtain ⟨s, h1, h2⟩ := ((lim.eventually_gt_atTop (ENNReal.ofReal C * A).toReal).and
      (eventually_ge_atTop s₃)).exists
    obtain ⟨_, _, _, h3⟩ := same s h2
    have h4 := ENNReal.toReal_mono hB h3
    rw [ENNReal.toReal_ofReal (by have := t1 s h2; positivity)] at h4
    linarith

theorem Coef.combine {α β : X → F} {c c' : 𝕜} (t : 𝕜) (h : Coef W r K α c) (h' : Coef W r K β c') :
    Coef W r K (α - t • β) (c - t * c') := by
  obtain ⟨C₁, s₁, h⟩ := h
  obtain ⟨C₂, s₂, h'⟩ := h'
  refine ⟨max C₁ 0 + ‖t‖ * max C₂ 0, max (max s₁ s₂) 0, fun s hs => ?_⟩
  have hs0 : 0 ≤ s := (le_max_right _ _).trans hs
  obtain ⟨e, h1, h2⟩ := h s ((le_max_left _ _).trans ((le_max_left _ _).trans hs))
  obtain ⟨e', h1', h2'⟩ := h' s ((le_max_right _ _).trans ((le_max_left _ _).trans hs))
  refine ⟨e + (-t) • e', ?_, ?_⟩
  · have h3 := W.add h1 (W.smul (-t) h1')
    have h4 : (α - c • K) + (-t) • (β - c' • K) = α - t • β - (c - t * c') • K := by
      rw [sub_smul, mul_smul, neg_smul, smul_sub]; abel
    rwa [h4] at h3
  · refine (N2_add_le _ _ _).trans ?_
    rw [N2_smul, add_mul, ENNReal.ofReal_add (by positivity) (by positivity), mul_assoc,
      ENNReal.ofReal_mul (norm_nonneg t), eNorm_neg, ofReal_norm]
    refine add_le_add (h2.trans (ENNReal.ofReal_le_ofReal ?_)) ?_
    · gcongr; exact le_max_left _ _
    · gcongr
      refine h2'.trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr; exact le_max_left _ _
end

/-- `ℋ^q`: the closed and coclosed `L²` forms of degree `q` -/
noncomputable def harmSpace (W : FormCalculus 𝕜 μ F) (Deg : ℕ → Submodule 𝕜 F) (q : ℕ) :
    Submodule 𝕜 (Lp F 2 μ) where
  carrier := {f | HasDeg μ Deg q f ∧ W.IsD univ f 0 ∧ Coclosed W f}
  zero_mem' := by
    have h := Lp.coeFn_zero F 2 μ
    refine ⟨h.mono fun x hx => by rw [hx]; exact zero_mem _, ?_, ?_⟩
    · exact W.congr (W.zero isOpen_univ) (h.mono fun x hx _ => hx.symm)
        (Eventually.of_forall fun _ _ => rfl)
    · intro β θ _ _ _ _
      rw [integral_congr_ae (g := fun _ => (0 : 𝕜)) (h.mono fun x hx => ?_), integral_zero]
      simp only [hx, Pi.zero_apply, inner_zero_left]
  add_mem' := by
    rintro f g ⟨f1, f2, f3⟩ ⟨g1, g2, g3⟩
    have h := Lp.coeFn_add f g
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [h, f1, g1] with x h1 h2 h3
      rw [h1]; exact add_mem h2 h3
    · have h1 := W.add f2 g2
      rw [add_zero] at h1
      exact W.congr h1 (h.mono fun x hx _ => hx.symm) (Eventually.of_forall fun _ _ => rfl)
    · intro β θ b1 b2 b3 b4
      have i1 : Integrable (fun x => ⟪f x, θ x⟫_𝕜) μ := integrable_inner_of_memLp (Lp.memLp f) b3
      have i2 : Integrable (fun x => ⟪g x, θ x⟫_𝕜) μ := integrable_inner_of_memLp (Lp.memLp g) b3
      have h1 : ∫ x, ⟪(f + g : Lp F 2 μ) x, θ x⟫_𝕜 ∂μ
          = ∫ x, (⟪f x, θ x⟫_𝕜 + ⟪g x, θ x⟫_𝕜) ∂μ := by
        refine integral_congr_ae (h.mono fun x hx => ?_)
        simp only [hx, Pi.add_apply, inner_add_left]
      rw [h1, integral_add i1 i2, f3 β θ b1 b2 b3 b4, g3 β θ b1 b2 b3 b4, add_zero]
  smul_mem' := by
    rintro c f ⟨f1, f2, f3⟩
    have h := Lp.coeFn_smul c f
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [h, f1] with x h1 h2
      rw [h1]; exact Submodule.smul_mem _ _ h2
    · have h1 := W.smul c f2
      rw [smul_zero] at h1
      exact W.congr h1 (h.mono fun x hx _ => hx.symm) (Eventually.of_forall fun _ _ => rfl)
    · intro β θ b1 b2 b3 b4
      have h1 : ∫ x, ⟪(c • f : Lp F 2 μ) x, θ x⟫_𝕜 ∂μ
          = ∫ x, (starRingEnd 𝕜 c) * ⟪f x, θ x⟫_𝕜 ∂μ := by
        refine integral_congr_ae (h.mono fun x hx => ?_)
        simp only [hx, Pi.smul_apply, inner_smul_left]
      rw [h1, integral_const_mul, f3 β θ b1 b2 b3 b4, mul_zero]

/-- the elements of `ℋ^q` are the `L²` harmonic forms of degree `q` -/
theorem mem_harmSpace (S : Setting W Deg r Harmonic) {q : ℕ} {f : Lp F 2 μ} :
    f ∈ harmSpace W Deg q ↔ HasDeg μ Deg q f ∧ Harmonic f := by
  rw [S.complete f (Lp.memLp f)]; rfl

/-- **Theorem 1.1 of the paper on Sen's conjecture**, from Theorem 5.2 (b), Lemma 5.12 and the standard
facts in `Setting`.  `k ≥ 2`, `l ∈ ℤ`.
(1) If `gcd(k,l) = 1`, then `dim ℋ^{2k-2} = 1` and `ℋ^q = 0` for `q ≠ 2k - 2`.
(2) If `gcd(k,l) > 1`, then `ℋ^q = 0` for all `q`. -/
theorem sen_theorem {k : ℕ} (hk : 2 ≤ k) (l : ℤ) (S : Setting W Deg r Harmonic) {K : X → F}
    {C s₀ : ℝ} (T : Thm52 W Deg r k l K C s₀) :
    (Int.gcd k l = 1 → Module.finrank 𝕜 (harmSpace W Deg (2 * k - 2)) = 1 ∧
      ∀ q, q ≠ 2 * k - 2 → harmSpace W Deg q = ⊥) ∧
    (1 < Int.gcd k l → ∀ q, harmSpace W Deg q = ⊥) := by
  have zero_of : ∀ f : Lp F 2 μ, Coclosed W f → Coef W r K f (0 : 𝕜) → f = 0 := by
    intro f h1 h2
    have h3 := vanish S (Lp.memLp f) h1 h2
    exact Lp.ext (h3.trans (Lp.coeFn_zero F 2 μ).symm)
  constructor
  · intro hg
    have ha : aNum k l = 2 * k - 2 := by unfold aNum; rw [hg]; omega
    refine ⟨?_, fun q hq => ?_⟩
    · -- the harmonic part of `K`
      have hKc := T.compact hg
      have hK : MemLp K 2 μ := by
        rw [memLp_iff_N2_univ, N2_univ_eq (isClosed_tsupport K).measurableSet
          fun x hx => image_eq_zero_of_notMem_tsupport hx]
        exact locL2_K S T _ hKc (subset_univ _)
      obtain ⟨h, d1, d2, d3, u, du, d4, d5⟩ := S.decomposition _ K T.deg hK T.closed
      obtain ⟨d6, d7⟩ := (S.complete h d2).mp d3
      set v : Lp F 2 μ := d2.toLp h with hv
      have hvh : v =ᵐ[μ] h := d2.coeFn_toLp
      have hvm : v ∈ harmSpace W Deg (2 * k - 2) := by
        refine ⟨?_, ?_, ?_⟩
        · rw [← ha]
          filter_upwards [hvh, d1] with x h1 h2
          rw [h1]; exact h2
        · exact W.congr d6 (hvh.mono fun x hx _ => hx.symm) (Eventually.of_forall fun _ _ => rfl)
        · intro β θ b1 b2 b3 b4
          rw [← d7 β θ b1 b2 b3 b4]
          exact integral_congr_ae (hvh.mono fun x hx => by simp only [hx])
      have hv0 : v ≠ 0 := by
        intro h0
        obtain ⟨κ, k1, k2, k3, k4⟩ := S.duality _ K T.deg (locL2_K S T) T.closed T.notExact
        apply k4
        have h1 : h =ᵐ[μ] 0 := hvh.symm.trans (by rw [h0]; exact Lp.coeFn_zero F 2 μ)
        have h2 : Tendsto (fun n => N2 μ univ (K - du n)) atTop (𝓝 0) := by
          refine d5.congr fun n => N2_congr ?_
          rw [Measure.restrict_univ]
          filter_upwards [h1] with x hx
          simp [hx]
        have h3 := tendsto_pair (𝕜 := 𝕜) k1 hK (fun n => (d4 n).2.2.1) h2
        refine tendsto_nhds_unique h3 (tendsto_const_nhds.congr fun n => ?_)
        exact (k3 _ _ (d4 n).1 (d4 n).2.1 (d4 n).2.2.1 (d4 n).2.2.2).symm
      obtain ⟨cv, e1, _, _⟩ := exists_coef S T (q := 2 * k - 2) hvm.1 (Lp.memLp v) hvm.2.1
      have hcv : cv ≠ 0 := fun h0 => hv0 (zero_of v hvm.2.2 (by rwa [h0] at e1))
      refine (finrank_eq_one_iff_of_ne_zero' (⟨v, hvm⟩ : harmSpace W Deg (2 * k - 2))
        (fun h0 => hv0 (congrArg Subtype.val h0))).mpr fun w => ?_
      obtain ⟨w, hw⟩ := w
      obtain ⟨cw, f1, _, _⟩ := exists_coef S T (q := 2 * k - 2) hw.1 (Lp.memLp w) hw.2.1
      refine ⟨cw / cv, Subtype.ext ?_⟩
      have h1 : w - (cw / cv) • v ∈ harmSpace W Deg (2 * k - 2) :=
        Submodule.sub_mem _ hw (Submodule.smul_mem _ _ hvm)
      have h2 : Coef W r K (w - (cw / cv) • v : Lp F 2 μ) (0 : 𝕜) := by
        have h3 := f1.combine (cw / cv) e1
        rw [div_mul_cancel₀ _ hcv, sub_self] at h3
        obtain ⟨C₁, s₁, h4⟩ := h3
        refine ⟨C₁, s₁, fun s hs => ?_⟩
        obtain ⟨e, h5, h6⟩ := h4 s hs
        refine ⟨e, W.congr h5 (Eventually.of_forall fun _ _ => rfl) ?_, h6⟩
        filter_upwards [Lp.coeFn_sub w ((cw / cv) • v), Lp.coeFn_smul (cw / cv) v] with x h7 h8 _
        simp only [Pi.sub_apply, Pi.smul_apply] at h7 h8 ⊢
        rw [h7, h8]
      exact (sub_eq_zero.mp (zero_of _ h1.2.2 h2)).symm
    · rw [Submodule.eq_bot_iff]
      intro f hf
      obtain ⟨c, h1, h2, _⟩ := exists_coef S T hf.1 (Lp.memLp f) hf.2.1
      rw [h2 (by rwa [ha])] at h1
      exact zero_of f hf.2.2 h1
  · intro hg q
    rw [Submodule.eq_bot_iff]
    intro f hf
    obtain ⟨c, h1, _, h3⟩ := exists_coef S T hf.1 (Lp.memLp f) hf.2.1
    rw [h3 (by unfold dNum; omega)] at h1
    exact zero_of f hf.2.2 h1

end Sen

end LeanCore
