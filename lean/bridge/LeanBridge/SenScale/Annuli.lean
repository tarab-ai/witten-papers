/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 1.6, part 2 (Section 5 of the paper on Sen's conjecture): closed forms on the annuli
`{α s < r < β s}` for large `s`.

* `ClSeq`, `ExactSeq`: the sequences of forms in which Proposition 5.10 is stated.
* `exists_bound`: the argument by contradiction which gives Lemmas 5.11 and 5.14 their constants.
* `Func`: a functional like `λ_*` or `μ_*`; `Ends`: a complete description of the closed forms of
  one degree on the annuli, with constants. `Ends.zero` (a degree without cohomology) and
  `Func.exists_ends` give this description from statements on sequences.
* `exactSeq_of_generator`: Lemma 5.14 in the form of sequences.
-/
import LeanBridge.SenScale.Forms

open Set Filter MeasureTheory Module Bundle
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace LeanBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {q n : ℕ}

namespace Sen5

/-- The annulus `{u < r < v}` (its interior, since `r` need not be continuous). -/
def Ann (r : M → ℝ) (u v : ℝ) : Set M := interior {x | u < r x ∧ r x < v}

theorem isOpen_Ann (r : M → ℝ) (u v : ℝ) : IsOpen (Ann r u v) := isOpen_interior

theorem mem_Ann {r : M → ℝ} {u v : ℝ} {x : M} (h : x ∈ Ann r u v) : u < r x ∧ r x < v :=
  interior_subset (s := {x | u < r x ∧ r x < v}) h

theorem Ann_mono (r : M → ℝ) {u v u' v' : ℝ} (hu : u ≤ u') (hv : v' ≤ v) :
    Ann r u' v' ⊆ Ann r u v :=
  interior_mono fun _ hx => ⟨hu.trans_lt hx.1, hx.2.trans_le hv⟩

variable (I) in
/-- **The class of `(θ_j)` is zero** on every smaller annulus: `θ_j = d e_j`,
`‖e_j‖ ≤ B s_j`. -/
def ExactSeq (r : M → ℝ) (α β : ℝ) (s : ℕ → ℝ) (θ : ℕ → Form I M ℂ q) : Prop :=
  ∀ α' β', α < α' → α' < β' → β' < β → ∃ B : ℝ, ∀ᶠ j in atTop,
    HasPrimitive (Ann r (α' * s j) (β' * s j)) (ENNReal.ofReal (B * s j)) (θ j)

variable {Γ : Type*} [Group Γ] [MulAction Γ M] {τ : Γ →* (ℂ →L[ℂ] ℂ)} {r : M → ℝ}

variable (I) in
/-- A closed section of the complex of bounded sequences: `ClosedSeq` for a general group. -/
def ClSeq (τ : Γ →* (ℂ →L[ℂ] ℂ)) (r : M → ℝ) (α β : ℝ) (s : ℕ → ℝ) (θ : ℕ → Form I M ℂ q) :
    Prop :=
  ∀ α' β', α < α' → α' < β' → β' < β → ∃ B : ℝ, ∀ᶠ j in atTop,
    Cl I τ (Ann r (α' * s j) (β' * s j)) (θ j) ∧
      normOn (Ann r (α' * s j) (β' * s j)) (θ j) ≤ ENNReal.ofReal B

/-- Forms which are closed on the whole annulus, with bounded norms. -/
theorem ClSeq.of_forall {α β : ℝ} {s : ℕ → ℝ} (hs : ∀ j, 0 ≤ s j) {θ : ℕ → Form I M ℂ q}
    (h : ∀ j, Cl I τ (Ann r (α * s j) (β * s j)) (θ j)) {B : ℝ}
    (hB : ∀ j, normOn (Ann r (α * s j) (β * s j)) (θ j) ≤ ENNReal.ofReal B) :
    ClSeq I τ r α β s θ := fun α' β' h1 _ h3 => ⟨B, Eventually.of_forall fun j => by
  have h4 := Ann_mono r (mul_le_mul_of_nonneg_right h1.le (hs j))
    (mul_le_mul_of_nonneg_right h3.le (hs j))
  exact ⟨(h j).mono (isOpen_Ann r _ _) h4, (normOn_mono h4 _).trans (hB j)⟩⟩

/-- **The argument by contradiction** in Lemmas 5.11 and 5.14: if every bounded sequence of closed
forms with the property `P` has class zero, then there are a constant `C` and a radius `s₁` such
that every closed form with the property `P` on the annulus at `s ≥ s₁` has on a smaller annulus a
primitive with `‖e‖ ≤ C s ‖θ‖`. The property is invariant under multiplication by numbers. -/
theorem exists_bound {α α' β' β : ℝ} (h1 : α < α') (h2 : α' < β') (h3 : β' < β)
    {P : ℝ → Form I M ℂ q → Prop} (hP : ∀ s θ (c : ℂ), P s θ → P s (c • θ))
    (h : ∀ s : ℕ → ℝ, (∀ j, 0 < s j) → Tendsto s atTop atTop → ∀ θ : ℕ → Form I M ℂ q,
      ClSeq I τ r α β s θ → (∀ j, Cl I τ (Ann r (α * s j) (β * s j)) (θ j)) →
        (∀ j, P (s j) (θ j)) → ExactSeq I r α β s θ) :
    ∃ C s₁ : ℝ, 0 ≤ C ∧ 0 < s₁ ∧ ∀ s ≥ s₁, ∀ θ : Form I M ℂ q,
      Cl I τ (Ann r (α * s) (β * s)) θ → P s θ → HasPrimitive (Ann r (α' * s) (β' * s))
        (ENNReal.ofReal (C * s) * normOn (Ann r (α * s) (β * s)) θ) θ := by
  by_contra hcon
  push Not at hcon
  -- a sequence of forms `ϑ_j` without a good primitive
  choose! s hs ϑ hϑ hPϑ hno using fun j : ℕ =>
    hcon (j + 1) (j + 1) (by positivity) (by positivity)
  have hs0 (j : ℕ) : 0 < s j := lt_of_lt_of_le (by positivity) (hs j)
  have hs1 : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun j => (le_add_of_nonneg_right zero_le_one).trans (hs j))
      tendsto_natCast_atTop_atTop
  set N : ℕ → ℝ≥0∞ := fun j => normOn (Ann r (α * s j) (β * s j)) (ϑ j) with hN
  have hsub (j : ℕ) : Ann r (α' * s j) (β' * s j) ⊆ Ann r (α * s j) (β * s j) :=
    Ann_mono r (mul_le_mul_of_nonneg_right h1.le (hs0 j).le)
      (mul_le_mul_of_nonneg_right h3.le (hs0 j).le)
  have hN0 (j : ℕ) : N j ≠ 0 := fun h0 => hno j
    ((hasPrimitive_of_normOn_eq_zero (isOpen_Ann r _ _) h0 _).mono (isOpen_Ann r _ _)
      (hsub j) le_rfl)
  have hNt (j : ℕ) : N j ≠ ⊤ := (hϑ j).ne_top
  have hN1 (j : ℕ) : 0 < (N j).toReal := ENNReal.toReal_pos (hN0 j) (hNt j)
  -- normalise the norms to 1
  let θ : ℕ → Form I M ℂ q := fun j => (((N j).toReal⁻¹ : ℝ) : ℂ) • ϑ j
  have hθ (j : ℕ) : normOn (Ann r (α * s j) (β * s j)) (θ j) = 1 := by
    rw [normOn_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (hN1 j)).le,
      ENNReal.ofReal_inv_of_pos (hN1 j), ENNReal.ofReal_toReal (hNt j)]
    exact ENNReal.inv_mul_cancel (hN0 j) (hNt j)
  have hcl (j : ℕ) : Cl I τ (Ann r (α * s j) (β * s j)) (θ j) := (hϑ j).smul _
  obtain ⟨B, hB⟩ := h s hs0 hs1 θ
    (.of_forall (fun j => (hs0 j).le) hcl fun j => (hθ j).trans_le (ENNReal.ofReal_one.symm.le)) hcl
      (fun j => hP _ _ _ (hPϑ j)) α' β' h1 h2 h3
  obtain ⟨j, hj, hjB⟩ := (hB.and (eventually_ge_atTop ⌈B⌉₊)).exists
  refine hno j ?_
  have h4 := hj.smul ((N j).toReal : ℂ)
  have h5 : ((N j).toReal : ℂ) • θ j = ϑ j := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (hN1 j).ne', Complex.ofReal_one, one_smul]
  rw [h5] at h4
  refine h4.mono (isOpen_Ann r _ _) subset_rfl ?_
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hN1 j).le,
    ENNReal.ofReal_toReal (hNt j), mul_comm]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hs0 j).le)) _
  exact (Nat.le_ceil B).trans (le_add_of_le_of_nonneg (Nat.cast_le.2 hjB) zero_le_one)

/-! ### Functionals and forms near infinity -/

/-- **A functional on the closed forms of degree `n` near infinity**, as `λ_*` and `μ_*` in the
paper: `θ ↦ ∫ ⟨m t, θ⟩`, where `m t` is coclosed with compact support in `{t < r < 3t}` and
`‖m t‖ ≤ C t^{-p}`. The value does not depend on `t`. -/
structure Func (τ : Γ →* (ℂ →L[ℂ] ℂ)) (r : M → ℝ) (p R C : ℝ)
    (m : ℝ → LpForm I ℂ n 2 (riemannianVolume I M)) : Prop where
  pos : 0 < R
  nonneg : 0 ≤ C
  coclosed : ∀ t ≥ R, m t ∈ LpForm.compactCoclosed I ℂ (riemannianVolume I M)
    (Ann r t (3 * t)) ℂ n
  norm_le : ∀ t ≥ R, ‖m t‖ ≤ C * t ^ (-p)
  indep : ∀ t ≥ R, ∀ t' ≥ R, ∀ u v, u ≤ t → u ≤ t' → 3 * t ≤ v → 3 * t' ≤ v →
    ∀ θ : Form I M ℂ n, Cl I τ (Ann r u v) θ →
      pair (m t : Form I M ℂ n) θ = pair (m t' : Form I M ℂ n) θ

/-- **The closed forms of degree `n` near infinity**, with constants: up to exact forms they are the
multiples of one form `w`, and the coefficient is a functional `m` as in `Func`. The norm of `w` on
the annulus at `t` is at most `C t^p`, and `p ≠ 1`. In a degree without cohomology `w = 0`. -/
structure Ends (τ : Γ →* (ℂ →L[ℂ] ℂ)) (r : M → ℝ) (p R C : ℝ) (w : Form I M ℂ n)
    (m : ℝ → LpForm I ℂ n 2 (riemannianVolume I M)) : Prop extends Func τ r p R C m where
  ne_one : p ≠ 1
  closed : ∀ u v, R ≤ u → Cl I τ (Ann r u v) w
  norm_w : ∀ t ≥ 4 * R, normOn (Ann r (1 / 4 * t) (8 * t)) w ≤ ENNReal.ofReal (C * t ^ p)
  split : ∀ t ≥ 4 * R, ∀ θ : Form I M ℂ n, Cl I τ (Ann r (1 / 4 * t) (8 * t)) θ →
    HasPrimitive (Ann r (1 / 2 * t) (4 * t))
      (ENNReal.ofReal (C * t) * normOn (Ann r (1 / 4 * t) (8 * t)) θ)
      (θ - pair (m t : Form I M ℂ n) θ • w)
  split' : ∀ t ≥ 4 * R, ∀ θ : Form I M ℂ n, Cl I τ (Ann r (1 * t) (4 * t)) θ →
    HasPrimitive (Ann r (√2 * t) (2 * √2 * t))
      (ENNReal.ofReal (C * t) * normOn (Ann r (1 * t) (4 * t)) θ)
      (θ - pair (m t : Form I M ℂ n) θ • w)

theorem Func.mono {p R C R' C' : ℝ} {m : ℝ → LpForm I ℂ n 2 (riemannianVolume I M)}
    (h : Func τ r p R C m) (hR : R ≤ R') (hC : C ≤ C') : Func τ r p R' C' m :=
  ⟨h.pos.trans_le hR, h.nonneg.trans hC, fun t ht => h.coclosed t (hR.trans ht),
    fun t ht => (h.norm_le t (hR.trans ht)).trans (mul_le_mul_of_nonneg_right hC
      (Real.rpow_nonneg (h.pos.le.trans (hR.trans ht)) _)),
    fun t ht t' ht' => h.indep t (hR.trans ht) t' (hR.trans ht')⟩

/-- The bound of the functional: `|m(θ)| ≤ C t^{-p} ‖θ‖`. -/
theorem Func.enorm_pair_le {p R C : ℝ} {m : ℝ → LpForm I ℂ n 2 (riemannianVolume I M)}
    (h : Func τ r p R C m) {t u v : ℝ} (ht : R ≤ t) (hu : u ≤ t) (hv : 3 * t ≤ v)
    {θ : Form I M ℂ n} (hθ : Cl I τ (Ann r u v) θ) :
    ‖pair (m t : Form I M ℂ n) θ‖ₑ ≤ ENNReal.ofReal (C * t ^ (-p)) * normOn (Ann r u v) θ :=
  (Sen5.enorm_pair_le (isOpen_Ann r u v) (LpForm.compactlySupportedIn_mono (Ann_mono r hu hv)
    (LpForm.compactCoclosed_le _ (h.coclosed t ht))) hθ.2.1).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (h.norm_le t ht)) _)

/-- **A degree without cohomology at infinity**: `w = 0` and `m = 0`. -/
theorem Ends.zero (h : ∀ α β, 0 < α → α < β → ∀ s : ℕ → ℝ, Tendsto s atTop atTop →
      ∀ θ : ℕ → Form I M ℂ n, ClSeq I τ r α β s θ → ExactSeq I r α β s θ) :
    ∃ R C, Ends τ r 0 R C (0 : Form I M ℂ n) fun _ => 0 := by
  have h2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2' : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  obtain ⟨C₁, s₁, hC₁, hs₁, k1⟩ := exists_bound (I := I) (τ := τ) (r := r) (q := n) (α := 1 / 4)
    (α' := 1 / 2) (β' := 4) (β := 8) (by norm_num) (by norm_num) (by norm_num)
    (P := fun _ _ => True) (fun _ _ _ _ => trivial) fun s _ hs θ hθ _ _ =>
      h _ _ (by norm_num) (by norm_num) s hs θ hθ
  obtain ⟨C₂, s₂, hC₂, hs₂, k2⟩ := exists_bound (I := I) (τ := τ) (r := r) (q := n) (α := 1)
    (α' := √2) (β' := 2 * √2) (β := 4) h2' (by linarith) (by linarith)
    (P := fun _ _ => True) (fun _ _ _ _ => trivial) fun s _ hs θ hθ _ _ =>
      h _ _ (by norm_num) (by norm_num) s hs θ hθ
  have hp (θ : Form I M ℂ n) :
      θ - pair ((0 : LpForm I ℂ n 2 (riemannianVolume I M)) : Form I M ℂ n) θ • (0 : Form I M ℂ n)
        = θ := by rw [smul_zero, sub_zero]
  refine ⟨max s₁ s₂, max C₁ C₂, ⟨⟨hs₁.trans_le (le_max_left _ _), hC₁.trans (le_max_left _ _),
    fun t _ => Submodule.zero_mem _, fun t ht => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩,
      by norm_num, fun u v _ => .zero (isOpen_Ann r u v), fun t _ => ?_, fun t ht θ hθ => ?_,
        fun t ht θ hθ => ?_⟩⟩
  · rw [norm_zero]
    exact mul_nonneg (hC₁.trans (le_max_left _ _)) (Real.rpow_nonneg
      (hs₁.le.trans ((le_max_left _ _).trans ht)) _)
  · rw [normOn_zero]; exact zero_le
  · have h0 : 0 < max s₁ s₂ := hs₁.trans_le (le_max_left _ _)
    rw [hp]
    refine (k1 t (by linarith [le_max_left s₁ s₂]) θ hθ trivial).mono (isOpen_Ann r _ _)
      subset_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  · have h0 : 0 < max s₁ s₂ := hs₁.trans_le (le_max_left _ _)
    rw [hp]
    refine (k2 t (by linarith [le_max_right s₁ s₂]) θ hθ trivial).mono (isOpen_Ann r _ _)
      subset_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

/-- **Lemma 5.11 (i) and Lemma 5.14**: from a form `w` with `m(w) = 1`, and from the statement that
bounded sequences with `m(θ_j) = 0` have class zero, a description with constants. -/
theorem Func.exists_ends {p R C C₁ : ℝ} {m : ℝ → LpForm I ℂ n 2 (riemannianVolume I M)}
    (hm : Func τ r p R C m) (hp : p ≠ 1) {w : Form I M ℂ n}
    (hw : ∀ u v, R ≤ u → Cl I τ (Ann r u v) w)
    (hw' : ∀ t ≥ 4 * R, normOn (Ann r (1 / 4 * t) (8 * t)) w ≤ ENNReal.ofReal (C₁ * t ^ p))
    (h1 : ∀ t ≥ R, pair (m t : Form I M ℂ n) w = 1)
    (h : ∀ α β, 1 / 4 ≤ α → α ≤ 1 → 4 ≤ β → β ≤ 8 → ∀ s : ℕ → ℝ, (∀ j, 0 < s j) →
      Tendsto s atTop atTop → ∀ θ : ℕ → Form I M ℂ n, ClSeq I τ r α β s θ →
        (∀ j, Cl I τ (Ann r (α * s j) (β * s j)) (θ j)) →
          (∀ j, pair (m (s j) : Form I M ℂ n) (θ j) = 0) → ExactSeq I r α β s θ) :
    ∃ R' C', R ≤ R' ∧ Ends τ r p R' C' w m := by
  have h2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2' : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hP : ∀ (s : ℝ) (θ : Form I M ℂ n) (c : ℂ), pair (m s : Form I M ℂ n) θ = 0 →
      pair (m s : Form I M ℂ n) (c • θ) = 0 := fun s θ c h0 => by rw [pair_smul, h0, mul_zero]
  obtain ⟨A₁, s₁, hA₁, hs₁, k1⟩ := exists_bound (I := I) (τ := τ) (r := r) (q := n) (α := 1 / 4)
    (α' := 1 / 2) (β' := 4) (β := 8) (by norm_num) (by norm_num) (by norm_num) hP
      (h _ _ le_rfl (by norm_num) (by norm_num) le_rfl)
  obtain ⟨A₂, s₂, hA₂, hs₂, k2⟩ := exists_bound (I := I) (τ := τ) (r := r) (q := n) (α := 1)
    (α' := √2) (β' := 2 * √2) (β := 4) h2' (by linarith) (by linarith) hP
      (h _ _ (by norm_num) le_rfl le_rfl (by norm_num))
  have hR := hm.pos
  have hC := hm.nonneg
  -- the estimate for `θ - m(θ) w` on an annulus which contains `{t < r < 3t}`
  have key (t u v : ℝ) (ht : 4 * R ≤ t) (hu : 1 / 4 * t ≤ u) (hu' : u ≤ t) (hv : 3 * t ≤ v)
      (hv' : v ≤ 8 * t) (θ : Form I M ℂ n) (hθ : Cl I τ (Ann r u v) θ) :
      Cl I τ (Ann r u v) (θ - pair (m t : Form I M ℂ n) θ • w) ∧
        pair (m t : Form I M ℂ n) (θ - pair (m t : Form I M ℂ n) θ • w) = 0 ∧
        normOn (Ann r u v) (θ - pair (m t : Form I M ℂ n) θ • w) ≤
          ENNReal.ofReal (1 + C * |C₁|) * normOn (Ann r u v) θ := by
    have ht0 : 0 < t := by linarith
    have a1 : Cl I τ (Ann r u v) w := hw u v (by linarith)
    have a2 := a1.smul (pair (m t : Form I M ℂ n) θ)
    have a3 := LpForm.compactlySupportedIn_mono (𝕜 := ℂ) (Ann_mono r hu' hv)
      (LpForm.compactCoclosed_le _ (hm.coclosed t (by linarith)))
    refine ⟨hθ.sub a2, ?_, (normOn_sub_le hθ.aesm a2.aesm).trans ?_⟩
    · rw [pair_sub a3 hθ.locMem a2.locMem, pair_smul, h1 t (by linarith), mul_one, sub_self]
    · rw [normOn_smul, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul,
        one_mul]
      refine add_le_add le_rfl ?_
      have a4 : normOn (Ann r u v) w ≤ ENNReal.ofReal (|C₁| * t ^ p) :=
        (normOn_mono (Ann_mono r hu hv') w).trans ((hw' t ht).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg ht0.le _))))
      refine (mul_le_mul' (hm.enorm_pair_le (by linarith) hu' hv hθ) a4).trans_eq ?_
      rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      rw [Real.rpow_neg ht0.le]
      field_simp
  have fin (t A A' : ℝ) (ht : 0 ≤ t) (hA : 0 ≤ A) (hA' : A * (1 + C * |C₁|) ≤ A') (N : ℝ≥0∞) :
      ENNReal.ofReal (A * t) * (ENNReal.ofReal (1 + C * |C₁|) * N) ≤
        ENNReal.ofReal (A' * t) * N := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) N
    calc A * t * (1 + C * |C₁|) = A * (1 + C * |C₁|) * t := by ring
      _ ≤ A' * t := by gcongr
  have b0 : R ≤ max R (max s₁ s₂) := le_max_left _ _
  have b1 : s₁ ≤ max R (max s₁ s₂) := (le_max_left _ _).trans (le_max_right _ _)
  have b2 : s₂ ≤ max R (max s₁ s₂) := (le_max_right _ _).trans (le_max_right _ _)
  set R' := max R (max s₁ s₂)
  set A := C + |C₁| + (A₁ + A₂) * (1 + C * |C₁|) with hA
  have c0 : 0 ≤ (A₁ + A₂) * (1 + C * |C₁|) := by positivity
  have c1 : A₁ * (1 + C * |C₁|) ≤ A := by
    have : 0 ≤ A₂ * (1 + C * |C₁|) := by positivity
    rw [hA, add_mul]; linarith [abs_nonneg C₁]
  have c2 : A₂ * (1 + C * |C₁|) ≤ A := by
    have : 0 ≤ A₁ * (1 + C * |C₁|) := by positivity
    rw [hA, add_mul]; linarith [abs_nonneg C₁]
  refine ⟨R', A, b0, ⟨hm.mono b0 (by linarith [abs_nonneg C₁]), hp,
    fun u v hu => hw u v (b0.trans hu), fun t ht => (hw' t (by linarith)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₁])
        (Real.rpow_nonneg (by linarith) _))), fun t ht θ hθ => ?_, fun t ht θ hθ => ?_⟩⟩
  · obtain ⟨d1, d2, d3⟩ := key t _ _ (by linarith) le_rfl (by linarith) (by linarith) le_rfl θ hθ
    exact (k1 t (by linarith) _ d1 d2).mono (isOpen_Ann r _ _) subset_rfl
      ((mul_le_mul_right d3 _).trans (fin t A₁ A (by linarith) hA₁ c1 _))
  · obtain ⟨d1, d2, d3⟩ := key t _ _ (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) θ hθ
    exact (k2 t (by linarith) _ d1 d2).mono (isOpen_Ann r _ _) subset_rfl
      ((mul_le_mul_right d3 _).trans (fin t A₂ A (by linarith) hA₂ c2 _))

/-- **Lemma 5.14, for sequences.** Let the bounded sequences of closed forms be generated, up to
sequences with class zero, by one sequence `v`, and let `w` be a form with `m(w) = 1` and with the
norm `≤ C₁ s^p` on the annuli. Then a sequence with `m(θ_j) = 0` has class zero. It is not used that
the numbers `c_j` are bounded. -/
theorem Func.exactSeq_of_generator {p R C C₁ : ℝ} {m : ℝ → LpForm I ℂ n 2 (riemannianVolume I M)}
    (hm : Func τ r p R C m) {w : Form I M ℂ n} (hw : ∀ u v, R ≤ u → Cl I τ (Ann r u v) w)
    (hw' : ∀ t ≥ 4 * R, normOn (Ann r (1 / 4 * t) (8 * t)) w ≤ ENNReal.ofReal (C₁ * t ^ p))
    (h1 : ∀ t ≥ R, pair (m t : Form I M ℂ n) w = 1) {α β : ℝ} (hα : 1 / 4 ≤ α) (hα' : α ≤ 1)
    (hβ : 4 ≤ β) (hβ' : β ≤ 8) {s : ℕ → ℝ} (hs0 : ∀ j, 0 < s j) (hs : Tendsto s atTop atTop)
    (h : ∃ v : ℕ → Form I M ℂ n, ClSeq I τ r α β s v ∧ ∀ θ : ℕ → Form I M ℂ n,
      ClSeq I τ r α β s θ → ∃ c : ℕ → ℂ, ExactSeq I r α β s fun j => θ j - c j • v j)
    {θ : ℕ → Form I M ℂ n} (hθ : ClSeq I τ r α β s θ)
    (hθ' : ∀ j, Cl I τ (Ann r (α * s j) (β * s j)) (θ j))
    (h0 : ∀ j, pair (m (s j) : Form I M ℂ n) (θ j) = 0) : ExactSeq I r α β s θ := by
  obtain ⟨v, hv, hgen⟩ := h
  have hR := hm.pos
  -- the forms `s^{-p} w` are bounded; for small `s` they are replaced by zero
  let W : ℕ → Form I M ℂ n := fun j =>
    if 4 * R ≤ s j then ((s j ^ (-p) : ℝ) : ℂ) • w else 0
  have hW : ClSeq I τ r α β s W := by
    refine .of_forall (B := |C₁|) (fun j => (hs0 j).le) (fun j => ?_) fun j => ?_
    · by_cases hj : 4 * R ≤ s j
      · simp only [W, ite_eq_left hj]
        exact (hw _ _ (by nlinarith [hs0 j])).smul _
      · simp only [W, ite_eq_right hj]
        exact .zero (isOpen_Ann r _ _)
    · by_cases hj : 4 * R ≤ s j
      · simp only [W, ite_eq_left hj]
        have h2 := Real.rpow_pos_of_pos (hs0 j) (-p)
        rw [normOn_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h2.le]
        refine (mul_le_mul_right ((normOn_mono (Ann_mono r (mul_le_mul_of_nonneg_right hα
          (hs0 j).le) (mul_le_mul_of_nonneg_right hβ' (hs0 j).le)) w).trans (hw' _ hj)) _).trans ?_
        rw [← ENNReal.ofReal_mul h2.le]
        refine ENNReal.ofReal_le_ofReal ((le_abs_self _).trans_eq ?_)
        rw [abs_mul, abs_mul, abs_of_pos h2, abs_of_pos (Real.rpow_pos_of_pos (hs0 j) p),
          mul_left_comm, ← Real.rpow_add (hs0 j)]
        simp
      · simp only [W, ite_eq_right hj, normOn_zero]
        exact zero_le
  obtain ⟨c, hc⟩ := hgen θ hθ
  obtain ⟨c', hc'⟩ := hgen W hW
  -- on a slightly smaller annulus everything is closed, and `m` can be applied
  have hev : ∀ᶠ j in atTop, c j = 0 := by
    have l1 : α < 11 / 10 := by linarith
    obtain ⟨_, hB₁⟩ := hv (11 / 10) (39 / 10) l1 (by norm_num) (by linarith)
    obtain ⟨_, hB₂⟩ := hc (11 / 10) (39 / 10) l1 (by norm_num) (by linarith)
    obtain ⟨_, hB₃⟩ := hc' (11 / 10) (39 / 10) l1 (by norm_num) (by linarith)
    filter_upwards [hB₁, hB₂, hB₃, hs.eventually_ge_atTop (4 * R)] with j e1 e2 e3 e4
    have hsj := hs0 j
    have hU := isOpen_Ann r (11 / 10 * s j) (39 / 10 * s j)
    have hmj := LpForm.compactCoclosed_mono (𝕜 := ℂ) (Ann_mono r
      (show 11 / 10 * s j ≤ 6 / 5 * s j by linarith)
        (show 3 * (6 / 5 * s j) ≤ 39 / 10 * s j by linarith)) n
          (hm.coclosed (6 / 5 * s j) (by linarith))
    have hmj' := LpForm.compactCoclosed_le (𝕜 := ℂ) _ hmj
    have hsub : Ann r (11 / 10 * s j) (39 / 10 * s j) ⊆ Ann r (α * s j) (β * s j) :=
      Ann_mono r (by nlinarith) (by nlinarith)
    have f1 : pair (m (6 / 5 * s j) : Form I M ℂ n) (θ j) = 0 := by
      rw [← h0 j]
      exact hm.indep _ (by linarith) _ (by linarith) _ _ (by nlinarith) (by nlinarith)
        (by nlinarith) (by nlinarith) _ (hθ' j)
    have hθj := (hθ' j).mono hU hsub
    have hwj : Cl I τ (Ann r (11 / 10 * s j) (39 / 10 * s j)) w := hw _ _ (by linarith)
    have f2 := pair_eq_zero hU hmj (hθj.sub (e1.1.smul (c j))).locMem ENNReal.ofReal_lt_top e2
    have hWj : W j = ((s j ^ (-p) : ℝ) : ℂ) • w := ite_eq_left e4
    simp only [hWj] at e3
    have f3 := pair_eq_zero hU hmj ((hwj.smul _).sub (e1.1.smul (c' j))).locMem
      ENNReal.ofReal_lt_top e3
    rw [pair_sub hmj' hθj.locMem (e1.1.smul (c j)).locMem, f1, zero_sub, neg_eq_zero, pair_smul]
      at f2
    rw [pair_sub hmj' (hwj.smul _).locMem (e1.1.smul (c' j)).locMem, pair_smul, pair_smul,
      h1 _ (by linarith), mul_one, sub_eq_zero] at f3
    refine (mul_eq_zero.1 f2).resolve_right fun f4 => ?_
    rw [f4, mul_zero] at f3
    exact (Real.rpow_pos_of_pos hsj (-p)).ne' (Complex.ofReal_eq_zero.1 f3)
  intro α' β' h2 h3 h4
  obtain ⟨B, hB⟩ := hc α' β' h2 h3 h4
  refine ⟨B, ?_⟩
  filter_upwards [hB, hev] with j e1 e2
  simpa only [e2, zero_smul, sub_zero] using e1

end Sen5

end LeanBridge
