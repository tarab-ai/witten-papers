/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 1.6, part 3 (Section 5 of the paper on Sen's conjecture): closed forms near infinity.

* `exists_infinity`: the form `K_∞` of (e:Kinf), glued from forms on the annuli.
* `Ends.exists_primitive`: primitives on the annuli `A_i`, `i ≤ N`, are glued to one primitive, with
  a bound (Step 1 in the proof of Theorem 5.2 (b)).
* `Ends.exact_near_infinity`, `Ends.eq_near_infinity`: Lemma 5.15 of the paper.

As before `t_i = 2^i t₀`, and `A_i` is the interior of `{t_i / 2 < r < 4 t_i}`.
-/
import LeanBridge.SenScale.Annuli

open Set Filter MeasureTheory Module Bundle
open LeanCore.Telescope (Ai Oi t_pos t_succ t_zero t_mono t_ge)
open scoped Manifold Topology ENNReal NNReal

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
/-- the radii `t_i = 2^i t₀` -/
local notation "𝓉" => LeanCore.Telescope.t

namespace LeanBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] {q n : ℕ}

namespace Sen5

variable {Γ : Type*} [Group Γ] [MulAction Γ M] {τ : Γ →* (ℂ →L[ℂ] ℂ)} {r : M → ℝ}

/-! ### The annuli `A_i` cover -/

theorem isOpen_Ai (r : M → ℝ) (t₀ : ℝ) (i : ℕ) : IsOpen (Ai r t₀ i) := isOpen_interior

section cover

variable {Cr : ℝ} (hCr : 0 ≤ Cr) (hr : ∀ x y, |r x - r y| ≤ Cr * (1 + dist x y))

include hCr hr in
theorem eventually_near (x : M) : ∀ᶠ y in 𝓝 x, |r y - r x| ≤ 2 * Cr := by
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  have h : dist y x < 1 := hy
  exact (hr y x).trans (by nlinarith)

include hCr hr in
theorem mem_Ann_of_near {x : M} {u v : ℝ} (hu : u + 2 * Cr < r x) (hv : r x + 2 * Cr < v) :
    x ∈ Ann r u v := by
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [eventually_near hCr hr x] with y hy
  rw [abs_le] at hy
  exact ⟨by linarith, by linarith⟩

include hCr hr in
/-- Every point with `t₀ ≤ r` is in one of the `A_i`, with `t_i ≤ r < 2 t_i`. -/
theorem exists_mem_Ai {t₀ : ℝ} (h0 : 0 < t₀) (ht : 200 * Cr ≤ t₀) {x : M} (hx : t₀ ≤ r x) :
    ∃ i, 𝓉 t₀ i ≤ r x ∧ r x < 2 * 𝓉 t₀ i ∧ x ∈ Ai r t₀ i := by
  obtain ⟨h1, h2⟩ := LeanCore.Telescope.idx_ge (a := 1) h0 one_pos (by linarith)
  set i := LeanCore.Telescope.idx t₀ 1 (r x)
  rw [t_succ] at h2
  have h3 := t_ge h0 i
  exact ⟨i, by linarith, by linarith, mem_Ann_of_near hCr hr (by linarith) (by linarith)⟩

theorem t_lt_iff {t₀ : ℝ} (h0 : 0 < t₀) {i j k : ℕ} : 𝓉 t₀ i < 2 ^ k * 𝓉 t₀ j ↔ i < j + k := by
  unfold LeanCore.Telescope.t
  rw [← mul_assoc, ← pow_add, mul_lt_mul_iff_left₀ h0, pow_lt_pow_iff_right₀ (by norm_num),
    add_comm k j]

include hCr hr in
/-- The annulus `{t/4 < r < 8t}` is covered by eight of the `A_j`. -/
theorem Ann_subset_biUnion {t₀ : ℝ} (h0 : 0 < t₀) (ht₀ : 200 * Cr ≤ t₀) {t : ℝ}
    (ht : 4 * t₀ ≤ t) : ∃ i, 𝓉 t₀ i ≤ t ∧ t < 2 * 𝓉 t₀ i ∧
      Ann r (1 / 4 * t) (8 * t) ⊆ ⋃ j ∈ Finset.Icc (i - 3) (i + 3), Ai r t₀ j := by
  obtain ⟨h1, h2⟩ := LeanCore.Telescope.idx_ge (a := 1) (ρ := t) h0 one_pos (by linarith)
  set i := LeanCore.Telescope.idx t₀ 1 t
  rw [t_succ] at h2
  refine ⟨i, by linarith, by linarith, fun x hx => ?_⟩
  obtain ⟨h3, h4⟩ := mem_Ann hx
  obtain ⟨j, h5, h6, h7⟩ := exists_mem_Ai hCr hr h0 ht₀ (x := x) (by linarith)
  have h8 : j < i + 4 := (t_lt_iff h0).1 (by linarith)
  have h9 : i < j + 3 := (t_lt_iff h0).1 (by linarith)
  exact mem_iUnion₂.2 ⟨j, Finset.mem_Icc.2 ⟨by omega, by omega⟩, h7⟩

/-- Powers of two numbers with a bounded quotient. -/
theorem rpow_le_of_near {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a ≤ c * b)
    (h' : b ≤ c * a) (ρ : ℝ) : a ^ ρ ≤ c ^ |ρ| * b ^ ρ := by
  rcases le_total 0 ρ with hρ | hρ
  · rw [abs_of_nonneg hρ, ← Real.mul_rpow hc.le hb.le]
    exact Real.rpow_le_rpow ha.le h hρ
  · rw [abs_of_nonpos hρ, Real.rpow_neg hc.le, ← Real.inv_rpow hc.le,
      ← Real.mul_rpow (by positivity) hb.le]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ hρ
    rwa [inv_mul_le_iff₀ hc]

/-- Powers of `t_j` and `t_i` for near indices. -/
theorem t_rpow_le {t₀ : ℝ} (h0 : 0 < t₀) {i j k : ℕ} (h : j ≤ i + k) (h' : i ≤ j + k) (ρ : ℝ) :
    𝓉 t₀ j ^ ρ ≤ ((2 : ℝ) ^ k) ^ |ρ| * 𝓉 t₀ i ^ ρ := by
  have key {a b : ℕ} (h : a ≤ b + k) : 𝓉 t₀ a ≤ 2 ^ k * 𝓉 t₀ b := by
    unfold LeanCore.Telescope.t
    rw [← mul_assoc, ← pow_add, add_comm k b]
    gcongr
    norm_num
  exact rpow_le_of_near (t_pos h0 j) (t_pos h0 i) (by positivity) (key h) (key h') ρ

/-- A sum over neighbouring annuli. -/
theorem sum_near_le {t₀ : ℝ} (h0 : 0 < t₀) {ρ D : ℝ} (hD : 0 ≤ D) {f : ℕ → ℝ≥0∞} (i k : ℕ)
    (hf : ∀ j ∈ Finset.Icc (i - k) (i + k), f j ≤ ENNReal.ofReal (D * 𝓉 t₀ j ^ ρ)) :
    ∑ j ∈ Finset.Icc (i - k) (i + k), f j ≤
      ENNReal.ofReal ((2 * k + 1) * (((2 : ℝ) ^ k) ^ |ρ| * D) * 𝓉 t₀ i ^ ρ) := by
  have hi := t_pos h0 i
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (((2 : ℝ) ^ k) ^ |ρ| * D * 𝓉 t₀ i ^ ρ))
    fun j hj => (hf j hj).trans (ENNReal.ofReal_le_ofReal ?_)).trans ?_
  · rw [Finset.mem_Icc] at hj
    calc D * 𝓉 t₀ j ^ ρ ≤ D * (((2 : ℝ) ^ k) ^ |ρ| * 𝓉 t₀ i ^ ρ) :=
          mul_le_mul_of_nonneg_left (t_rpow_le h0 (by omega) (by omega) ρ) hD
      _ = _ := by ring
  · rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), mul_assoc
      (2 * (k : ℝ) + 1)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [Nat.card_Icc]
    have h1 : i + k + 1 - (i - k) ≤ 2 * k + 1 := by omega
    exact_mod_cast h1

include hCr hr in
/-- A form that is closed on all the `A_i` is closed on every annulus with inner radius at least
`t₀`. -/
theorem cl_of_Ai {t₀ : ℝ} (h0 : 0 < t₀) (ht₀ : 200 * Cr ≤ t₀) {w : Form I M ℂ n}
    (h : ∀ i, Cl I τ (Ai r t₀ i) w) {u : ℝ} (hu : t₀ ≤ u) (v : ℝ) : Cl I τ (Ann r u v) w := by
  have h1 (x : M) (hx : x ∈ Ann r u v) :
      ∃ i ∈ Finset.range (⌈v / t₀⌉₊ + 1), x ∈ Ai r t₀ i := by
    obtain ⟨h2, h3⟩ := mem_Ann hx
    obtain ⟨i, h4, -, h5⟩ := exists_mem_Ai hCr hr h0 ht₀ (x := x) (by linarith)
    refine ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le ?_), h5⟩
    have h6 : (i : ℝ) * t₀ ≤ 𝓉 t₀ i := by
      unfold LeanCore.Telescope.t
      gcongr
      exact_mod_cast Nat.lt_two_pow_self.le
    exact_mod_cast ((le_div_iff₀ h0).2 (h6.trans (h4.trans h3.le))).trans (Nat.le_ceil _)
  have h2 : MHasWeakExtDeriv I (Ann r u v) w (0 : Form I M ℂ (n + 1)) :=
    .of_locally (isOpen_Ann r u v) fun x hx =>
      let ⟨i, _, hi⟩ := h1 x hx
      ⟨_, hi, (h i).2.2⟩
  refine ⟨fun γ x hx => ?_, inL2_of_lt_top h2 ?_, h2⟩
  · obtain ⟨i, -, hi⟩ := h1 x hx
    exact (h i).1 γ x hi
  · have h3 : Ann r u v ⊆ ⋃ i ∈ Finset.range (⌈v / t₀⌉₊ + 1), Ai r t₀ i := fun x hx =>
      mem_iUnion₂.2 (by simpa only [exists_prop] using h1 x hx)
    refine (normOn_mono h3 w).trans_lt ((normOn_biUnion_le _ _ w).trans_lt ?_)
    exact ENNReal.sum_lt_top.2 fun i _ => (h i).2.1.normOn_lt_top

end cover

/-- The right side of the telescoping lemma, for norms which are at most a multiple of `t_j^ρ`. -/
theorem telescoping_sum_le {t₀ Cr : ℝ} (h0 : 0 < t₀) (hCr : 0 ≤ Cr) {ρ D₁ D₂ D₃ : ℝ} (hD₁ : 0 ≤ D₁)
    (hD₂ : 0 ≤ D₂) (hD₃ : 0 ≤ D₃) {J : ℕ∞} {x y y' : ℕ → ℝ≥0∞}
    (hx : ∀ j : ℕ, (j : ℕ∞) ≤ J → x j ≤ ENNReal.ofReal (D₁ * 𝓉 t₀ j ^ ρ))
    (hy : ∀ j : ℕ, (j : ℕ∞) < J → y j ≤ ENNReal.ofReal (D₂ * 𝓉 t₀ j ^ ρ))
    (hy' : ∀ j : ℕ, (j : ℕ∞) < J → y' j ≤ ENNReal.ofReal (D₂ * 𝓉 t₀ j ^ ρ)) (i : ℕ) :
    ENNReal.ofReal (2 + 2 * Cr) * ∑ j ∈ Finset.Icc (i - 2) (i + 2),
        ((if (j : ℕ∞) ≤ J then x j else 0) + if (j : ℕ∞) < J then y j +
          ENNReal.ofReal (𝓉 t₀ j)⁻¹ * (ENNReal.ofReal (D₃ * 𝓉 t₀ j) * y' j) else 0) ≤
      ENNReal.ofReal ((2 + 2 * Cr) * ((2 * (2 : ℕ) + 1) *
        (((2 : ℝ) ^ 2) ^ |ρ| * (D₁ + (D₂ + D₃ * D₂)))) * 𝓉 t₀ i ^ ρ) := by
  rw [mul_assoc (2 + 2 * Cr), ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_right (sum_near_le h0 (by positivity) i 2 fun j _ => ?_) _
  have hj := t_pos h0 j
  have hjρ := Real.rpow_nonneg hj.le ρ
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ ?_
  · split_ifs with h
    · exact hx j h
    · exact zero_le
  · split_ifs with h
    · rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
      refine add_le_add (hy j h) ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ENNReal.ofReal_mul hD₃]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) (hy' j h)
      field_simp
    · exact zero_le

section glue

variable [IsRiemannianManifold I M] [ContMDiffConstSMul I ∞ Γ M] [Finite Γ]
  (hΓ : IsIsometricAction I (riemannianVolume I M) τ)
  (hrΓ : ∀ (γ : Γ) x, r (γ • x) = r x) {Cr : ℝ} (hCr : 0 ≤ Cr)
  (hr : ∀ x y, |r x - r y| ≤ Cr * (1 + dist x y))

include hΓ hrΓ hCr hr in
/-- **The form `K_∞`** of (e:Kinf): a form `w`, closed near infinity, with `m(w) = 1` and with the
norm `≤ C t^p` on the annuli. It is glued from forms on the annuli at `t_i`. For the value
`m(w) = 1` the functional is needed on the thin annulus `{1.3 t < r < 1.5 t}`, where `w` is one of
these forms. -/
theorem Func.exists_infinity {p R C C' : ℝ} {m : ℝ → LpForm I ℂ n 2 (riemannianVolume I M)}
    (hm : Func τ r p R C m) (hC' : 0 ≤ C')
    (hφ : ∀ t ≥ R, ∃ φ ∈ LpForm.compactCoclosed I ℂ (riemannianVolume I M)
      (Ann r (1.3 * t) (1.5 * t)) ℂ n, ∀ θ : Form I M ℂ n, Cl I τ (Ann r t (3 * t)) θ →
        pair (φ : Form I M ℂ n) θ = pair (m t : Form I M ℂ n) θ)
    (hs : ∀ t ≥ R, ∀ θ : Form I M ℂ n, Cl I τ (Ann r (1 * t) (4 * t)) θ →
      pair (m t : Form I M ℂ n) θ = 0 → HasPrimitive (Ann r (√2 * t) (2 * √2 * t))
        (ENNReal.ofReal (C' * t) * normOn (Ann r (1 * t) (4 * t)) θ) θ)
    (hw : ∀ t ≥ R, ∃ w : Form I M ℂ n, Cl I τ (Ann r (1 / 4 * t) (8 * t)) w ∧
      pair (m t : Form I M ℂ n) w = 1 ∧
        normOn (Ann r (1 / 4 * t) (8 * t)) w ≤ ENNReal.ofReal (C' * t ^ p)) :
    ∃ (w : Form I M ℂ n) (R' C'' : ℝ), R ≤ R' ∧ (∀ u v, R' ≤ u → Cl I τ (Ann r u v) w) ∧
      (∀ t ≥ 4 * R', normOn (Ann r (1 / 4 * t) (8 * t)) w ≤ ENNReal.ofReal (C'' * t ^ p)) ∧
      ∀ t ≥ R', pair (m t : Form I M ℂ n) w = 1 := by
  have q1 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have q2 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  set t₀ := max R (200 * Cr)
  have hR : R ≤ t₀ := le_max_left _ _
  have h0 : 0 < t₀ := hm.pos.trans_le hR
  have ht₀ : 200 * Cr ≤ t₀ := le_max_right _ _
  have htR (i : ℕ) : R ≤ 𝓉 t₀ i := hR.trans (t_ge h0 i)
  choose w hw1 hw2 hw3 using fun i => hw (𝓉 t₀ i) (htR i)
  -- the differences on the overlaps
  have hd (i : ℕ) : Cl I τ (Ann r (1 * 𝓉 t₀ i) (4 * 𝓉 t₀ i)) (w i - w (i + 1)) := by
    have hi := t_pos h0 i
    refine ((hw1 i).mono (isOpen_Ann r _ _) (Ann_mono r (by linarith) (by linarith))).sub
      ((hw1 (i + 1)).mono (isOpen_Ann r _ _) (Ann_mono r ?_ ?_)) <;> rw [t_succ] <;> linarith
  have hd0 (i : ℕ) : pair (m (𝓉 t₀ i) : Form I M ℂ n) (w i - w (i + 1)) = 0 := by
    have hi := t_pos h0 i
    have h1 := LpForm.compactlySupportedIn_mono (𝕜 := ℂ) (Ann_mono r
      (show 1 * 𝓉 t₀ i ≤ 𝓉 t₀ i by linarith) (show 3 * 𝓉 t₀ i ≤ 4 * 𝓉 t₀ i by linarith))
        (LpForm.compactCoclosed_le _ (hm.coclosed _ (htR i)))
    have h2 : pair (m (𝓉 t₀ i) : Form I M ℂ n) (w (i + 1)) = 1 := by
      rw [← hw2 (i + 1)]
      refine hm.indep _ (htR i) _ (htR (i + 1)) _ _ ?_ ?_ ?_ ?_ _ (hw1 (i + 1)) <;>
        rw [t_succ] <;> linarith
    rw [pair_sub h1
      ((hw1 i).mono (isOpen_Ann r _ _) (Ann_mono r (by linarith) (by linarith))).locMem
      ((hw1 (i + 1)).mono (isOpen_Ann r _ _) (Ann_mono r (by rw [t_succ]; linarith)
        (by rw [t_succ]; linarith))).locMem, hw2, h2, sub_self]
  have hdn (i : ℕ) : normOn (Ann r (1 * 𝓉 t₀ i) (4 * 𝓉 t₀ i)) (w i - w (i + 1)) ≤
      ENNReal.ofReal (C' * (1 + 2 ^ |p|) * 𝓉 t₀ i ^ p) := by
    have hi := t_pos h0 i
    have hip := Real.rpow_nonneg hi.le p
    have a1 : Ann r (1 * 𝓉 t₀ i) (4 * 𝓉 t₀ i) ⊆ Ann r (1 / 4 * 𝓉 t₀ i) (8 * 𝓉 t₀ i) :=
      Ann_mono r (by linarith) (by linarith)
    have a2 : Ann r (1 * 𝓉 t₀ i) (4 * 𝓉 t₀ i) ⊆ Ann r (1 / 4 * 𝓉 t₀ (i + 1)) (8 * 𝓉 t₀ (i + 1)) :=
      Ann_mono r (by rw [t_succ]; linarith) (by rw [t_succ]; linarith)
    refine (normOn_sub_le ((hw1 i).2.1.mono a1).aestronglyMeasurable
      ((hw1 (i + 1)).2.1.mono a2).aestronglyMeasurable).trans ?_
    rw [mul_add, mul_one, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ((normOn_mono a1 _).trans (hw3 i)) (((normOn_mono a2 _).trans
      (hw3 (i + 1))).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC'
    have := t_rpow_le h0 (i := i) (j := i + 1) (k := 1) (by omega) (by omega) p
    rwa [pow_one] at this
  have hO (i : ℕ) : Oi r t₀ i ⊆ Ann r (1 * 𝓉 t₀ i) (4 * 𝓉 t₀ i) := by
    have hi := t_pos h0 i
    exact Ann_mono r (by nlinarith) (by nlinarith)
  have hA (i : ℕ) : Ai r t₀ i ⊆ Ann r (1 / 4 * 𝓉 t₀ i) (8 * 𝓉 t₀ i) := by
    have hi := t_pos h0 i
    exact Ann_mono r (by linarith) (by linarith)
  obtain ⟨W, hW1, hW2, hW3, hW4⟩ := telescoping_equivariant_shell hΓ hrΓ hCr hr h0 ht₀ (J := ⊤)
    (θ := (0 : Form I M ℂ (n + 1))) (fun γ => Eventually.of_forall fun x _ =>
      congrFun (map_zero (twistedPullbackₗ I (n + 1) τ γ)) x) (e := w)
    (B := fun i => ENNReal.ofReal (C' * 𝓉 t₀ i) *
      normOn (Ann r (1 * 𝓉 t₀ i) (4 * 𝓉 t₀ i)) (w i - w (i + 1)))
    (fun i _ => (hw1 i).2.2.mono (hA i) (isOpen_Ai r t₀ i))
    fun i _ => hs _ (htR i) _ (hd i) (hd0 i)
  have hWn (i : ℕ) := (hW4 i le_top).trans (telescoping_sum_le h0 hCr hC'
    (show 0 ≤ C' * (1 + 2 ^ |p|) by positivity) hC' (ρ := p)
    (fun j _ => (normOn_mono (hA j) _).trans (hw3 j)) (fun j _ => (normOn_mono (hO j) _).trans
      (hdn j)) (fun j _ => hdn j) i)
  set D := (2 + 2 * Cr) * ((2 * ((2 : ℕ) : ℝ) + 1) *
    (((2 : ℝ) ^ 2) ^ |p| * (C' + (C' * (1 + 2 ^ |p|) + C' * (C' * (1 + 2 ^ |p|)))))) with hDdef
  have hD : 0 ≤ D := by positivity
  have hWA (i : ℕ) : Cl I τ (Ai r t₀ i) W := by
    have h1 := hW1.mono (V := Ai r t₀ i) (subset_iUnion₂_of_subset i le_top subset_rfl)
      (isOpen_Ai r t₀ i)
    exact ⟨fun γ x _ => hW2 γ x, inL2_of_lt_top h1 ((hWn i).trans_lt ENNReal.ofReal_lt_top), h1⟩
  have hcl (u v : ℝ) (hu : t₀ ≤ u) : Cl I τ (Ann r u v) W := cl_of_Ai hCr hr h0 ht₀ hWA hu v
  refine ⟨W, t₀, (2 * ((3 : ℕ) : ℝ) + 1) * (((2 : ℝ) ^ 3) ^ |p| * D) * 2 ^ |p|, hR,
    hcl, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨i, h1, h2, h3⟩ := Ann_subset_biUnion hCr hr h0 ht₀ ht
    refine (normOn_mono h3 W).trans ((normOn_biUnion_le _ _ W).trans
      ((sum_near_le h0 hD i 3 fun j _ => hWn j).trans (ENNReal.ofReal_le_ofReal ?_)))
    rw [mul_assoc _ ((2 : ℝ) ^ |p|)]
    have hi := t_pos h0 i
    exact mul_le_mul_of_nonneg_left (rpow_le_of_near hi (by linarith) two_pos (by linarith)
      (by linarith) p) (by positivity)
  · have h1 : pair (m t : Form I M ℂ n) W = pair (m t₀ : Form I M ℂ n) W :=
      hm.indep t (hR.trans ht) t₀ hR t₀ (3 * t) ht le_rfl le_rfl (by linarith) W (hcl _ _ le_rfl)
    obtain ⟨φ, hφ1, hφ2⟩ := hφ t₀ hR
    have h2 : 𝓉 t₀ 0 = t₀ := t_zero t₀
    have h3 : Ann r (1.3 * t₀) (1.5 * t₀) ⊆ Ann r (1 / 4 * 𝓉 t₀ 0) (8 * 𝓉 t₀ 0) := by
      rw [h2]
      exact Ann_mono r (by linarith) (by linarith)
    rw [h1, ← hφ2 W (hcl _ _ le_rfl), pair_congr (θ' := w 0) (LpForm.compactCoclosed_le _ hφ1)
      (Eventually.of_forall fun x hx => ?_), hφ2 (w 0) ((hw1 0).mono (isOpen_Ann r _ _) ?_)]
    · have h4 := hw2 0
      rwa [h2] at h4
    · rw [h2]
      exact Ann_mono r (by linarith) (by linarith)
    · have h4 := mem_Ann hx
      exact hW3 0 le_top x (fun γ => (hw1 0).1 γ x (h3 hx)) (by rw [h2]; linarith [h4.1])
        (by rw [h2]; linarith [h4.2])

variable (I) in
include I hrΓ in
theorem mapsTo_Ann (u v : ℝ) (γ : Γ) :
    MapsTo (fun x : M => γ • x) (Ann r u v) (Ann r u v) :=
  mapsTo_interior_of_invariant I hrΓ {y | u < y ∧ y < v} γ

include hΓ hrΓ hCr hr in
/-- **Primitives on the annuli, glued to one primitive.** Let `θ = de_i` on `A_i` for `i ≤ J`. On
the overlap `e_i - e_{i+1}` is exact up to `c_i w`, `c_i = m(e_i - e_{i+1})`. If
`c'_i = c'_{i+1} + c_i`, then the forms `e_i - c'_i w` satisfy the assumptions of the telescoping
lemma. -/
theorem Ends.telescope {p R C : ℝ} {w : Form I M ℂ n}
    {m : ℝ → LpForm I ℂ n 2 (riemannianVolume I M)} (h : Ends τ r p R C w m) {t₀ : ℝ}
    (hR : 4 * R ≤ t₀) (ht₀ : 200 * Cr ≤ t₀) {J : ℕ∞} {θ : Form I M ℂ (n + 1)}
    (hθ : ∀ i : ℕ, (i : ℕ∞) ≤ J → IsEquivariantFormOn I τ θ (Ai r t₀ i)) {e : ℕ → Form I M ℂ n}
    (he : ∀ i : ℕ, (i : ℕ∞) ≤ J → MHasWeakExtDeriv I (Ai r t₀ i) (e i) θ)
    (he' : ∀ i : ℕ, (i : ℕ∞) ≤ J → IsEquivariantFormOn I τ (e i) univ)
    (hen : ∀ i : ℕ, (i : ℕ∞) ≤ J → normOn (Ai r t₀ i) (e i) < ⊤) {c' : ℕ → ℂ}
    (hc' : ∀ i : ℕ, (i : ℕ∞) < J →
      c' i = c' (i + 1) + pair (m (𝓉 t₀ i) : Form I M ℂ n) (e i - e (i + 1))) :
    ∃ e' : Form I M ℂ n, MHasWeakExtDeriv I (⋃ (i : ℕ) (_ : (i : ℕ∞) ≤ J), Ai r t₀ i) e' θ ∧
      IsEquivariantFormOn I τ e' univ ∧ ∀ i : ℕ, (i : ℕ∞) ≤ J →
      normOn (Ai r t₀ i) e' ≤ ENNReal.ofReal (2 + 2 * Cr) * ∑ j ∈ Finset.Icc (i - 2) (i + 2),
        ((if (j : ℕ∞) ≤ J then normOn (Ai r t₀ j) (e j - c' j • w) else 0) +
          if (j : ℕ∞) < J then
            normOn (Oi r t₀ j) ((e j - c' j • w) - (e (j + 1) - c' (j + 1) • w)) +
              ENNReal.ofReal (𝓉 t₀ j)⁻¹ * (ENNReal.ofReal (C * 𝓉 t₀ j) *
              normOn (Ann r (1 * 𝓉 t₀ j) (4 * 𝓉 t₀ j)) (e j - e (j + 1))) else 0) := by
  have h0 : 0 < t₀ := by linarith [h.pos]
  have hti (i : ℕ) : 4 * R ≤ 𝓉 t₀ i := hR.trans (t_ge h0 i)
  have hwA (i : ℕ) : Cl I τ (Ai r t₀ i) w := h.closed _ _ (by linarith [hti i, h.pos])
  -- the overlap of `A_i` and `A_{i+1}`
  have hz (i : ℕ) (hi : (i : ℕ∞) < J) : HasPrimitive (Oi r t₀ i) (ENNReal.ofReal (C * 𝓉 t₀ i) *
      normOn (Ann r (1 * 𝓉 t₀ i) (4 * 𝓉 t₀ i)) (e i - e (i + 1)))
        (e i - c' i • w - (e (i + 1) - c' (i + 1) • w)) := by
    have hi0 := t_pos h0 i
    have hi1 : ((i + 1 : ℕ) : ℕ∞) ≤ J := by push_cast; exact Order.add_one_le_of_lt hi
    have a1 : Ann r (1 * 𝓉 t₀ i) (4 * 𝓉 t₀ i) ⊆ Ai r t₀ i := Ann_mono r (by linarith) le_rfl
    have a2 : Ann r (1 * 𝓉 t₀ i) (4 * 𝓉 t₀ i) ⊆ Ai r t₀ (i + 1) :=
      Ann_mono r (by rw [t_succ]; linarith) (by rw [t_succ]; linarith)
    have b1 := inL2_of_lt_top (he i hi.le) (hen i hi.le)
    have b2 := inL2_of_lt_top (he (i + 1) hi1) (hen (i + 1) hi1)
    have hd : Cl I τ (Ann r (1 * 𝓉 t₀ i) (4 * 𝓉 t₀ i)) (e i - e (i + 1)) := by
      refine ⟨fun γ x _ => ?_, (b1.mono a1).sub (b2.mono a2),
        (((he i hi.le).mono a1 (isOpen_Ann r _ _)).sub ((he (i + 1) hi1).mono a2
          (isOpen_Ann r _ _))).congr (fun _ _ => rfl) fun _ _ => sub_self _⟩
      rw [← twistedPullbackₗ_apply, map_sub, Pi.sub_apply, Pi.sub_apply, twistedPullbackₗ_apply,
        twistedPullbackₗ_apply, he' i hi.le γ x (mem_univ x), he' (i + 1) hi1 γ x (mem_univ x)]
    have h4 := h.split' _ (hti i) _ hd
    have h5 : e i - c' i • w - (e (i + 1) - c' (i + 1) • w) =
        e i - e (i + 1) - pair (m (𝓉 t₀ i) : Form I M ℂ n) (e i - e (i + 1)) • w := by
      rw [hc' i hi, add_smul]
      abel
    exact h5 ▸ h4
  obtain ⟨e', h1, h2, -, h3⟩ := telescoping_equivariant_shell hΓ hrΓ hCr hr h0 ht₀ (J := J)
    (θ := θ) (fun γ => Eventually.of_forall fun x hx => by
      obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.1 hx
      exact hθ i hi γ x hx') (e := fun i => e i - c' i • w)
    (B := fun i => ENNReal.ofReal (C * 𝓉 t₀ i) *
      normOn (Ann r (1 * 𝓉 t₀ i) (4 * 𝓉 t₀ i)) (e i - e (i + 1)))
    (fun i hi => ((he i hi).sub ((hwA i).smul (c' i)).2.2).congr (fun _ _ => rfl)
      fun _ _ => sub_zero _) hz
  exact ⟨e', h1, fun γ x _ => h2 γ x, h3⟩

/-- **The correction of the primitives**: a sequence `c'` with `c'_i = c'_{i+1} + c_i` for `i < N`,
with a bound. For `p > 1` one adds from above, for `p < 1` from below. -/
theorem exists_correction {p : ℝ} (hp : p ≠ 1) :
    ∃ K, 0 ≤ K ∧ ∀ t₀ > 0, ∀ (N : ℕ) (c : ℕ → ℂ) (B : ℝ), 0 ≤ B →
      (∀ i < N, ‖c i‖ ≤ B * 𝓉 t₀ i ^ (1 - p)) →
      ∃ c' : ℕ → ℂ, (∀ i < N, c' i = c' (i + 1) + c i) ∧
        ∀ i ≤ N, ‖c' i‖ ≤ K * B * 𝓉 t₀ i ^ (1 - p) := by
  set x : ℝ := 2 ^ (1 - p)
  have hx0 : 0 < x := by positivity
  have hts (t₀ : ℝ) (h0 : 0 < t₀) (i : ℕ) : 𝓉 t₀ (i + 1) ^ (1 - p) = x * 𝓉 t₀ i ^ (1 - p) := by
    rw [t_succ, Real.mul_rpow two_pos.le (t_pos h0 i).le]
  rcases lt_or_gt_of_ne hp with h | h
  · have hx : 1 < x := Real.one_lt_rpow one_lt_two (by linarith)
    refine ⟨1 / (x - 1), by have := sub_pos.2 hx; positivity, fun t₀ h0 N c B hB hc =>
      ⟨fun i => -∑ j ∈ Finset.range i, c j, fun i _ => ?_, fun i => ?_⟩⟩
    · beta_reduce
      rw [Finset.sum_range_succ]
      ring
    · induction i with
      | zero =>
        intro _
        beta_reduce
        have := sub_pos.2 hx
        have := Real.rpow_nonneg (t_pos h0 0).le (1 - p)
        rw [Finset.sum_range_zero, neg_zero, norm_zero]
        positivity
      | succ i ih =>
        intro hi
        beta_reduce
        rw [Finset.sum_range_succ, neg_add]
        refine (norm_add_le _ _).trans ((add_le_add (ih (by omega))
          ((norm_neg _).trans_le (hc i (by omega)))).trans_eq ?_)
        rw [hts t₀ h0]
        have : x - 1 ≠ 0 := (sub_pos.2 hx).ne'
        field_simp
        ring
  · have hx : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    refine ⟨1 / (1 - x), by have := sub_pos.2 hx; positivity, fun t₀ h0 N c B hB hc =>
      ⟨fun i => ∑ j ∈ Finset.Ico i N, c j, fun i hi => ?_, fun i hi => ?_⟩⟩
    · beta_reduce
      rw [Finset.sum_eq_sum_Ico_succ_bot hi, add_comm]
    · refine Nat.decreasingInduction (motive := fun i _ => ‖∑ j ∈ Finset.Ico i N, c j‖ ≤
        1 / (1 - x) * B * 𝓉 t₀ i ^ (1 - p)) (fun i hi ih => ?_) ?_ hi
      · rw [Finset.sum_eq_sum_Ico_succ_bot hi]
        refine (norm_add_le _ _).trans ((add_le_add (hc i hi) ih).trans_eq ?_)
        rw [hts t₀ h0]
        have : 1 - x ≠ 0 := (sub_pos.2 hx).ne'
        field_simp
        ring
      · have := sub_pos.2 hx
        have := Real.rpow_nonneg (t_pos h0 N).le (1 - p)
        rw [Finset.Ico_self, Finset.sum_empty, norm_zero]
        positivity

include hΓ hrΓ hCr hr in
/-- **Step 1 in the proof of Theorem 5.2 (b)**: if `θ` has on every `A_i`, `i ≤ N`, a primitive with
norm `≤ B t_i`, then it has one primitive `e` on the union, with `‖e‖_{A_i} ≤ C' B t_i`. The number
`C'` does not depend on `N` and `θ`. -/
theorem Ends.exists_primitive {p R C : ℝ} {w : Form I M ℂ n}
    {m : ℝ → LpForm I ℂ n 2 (riemannianVolume I M)} (h : Ends τ r p R C w m) :
    ∃ C', 0 ≤ C' ∧ ∀ t₀ : ℝ, 4 * R ≤ t₀ → 200 * Cr ≤ t₀ →
      ∀ (N : ℕ) (θ : Form I M ℂ (n + 1)) (B : ℝ), 0 ≤ B →
      (∀ i ≤ N, IsEquivariantFormOn I τ θ (Ai r t₀ i)) →
      (∀ i ≤ N, HasPrimitive (Ai r t₀ i) (ENNReal.ofReal (B * 𝓉 t₀ i)) θ) →
      ∃ e : Form I M ℂ n, MHasWeakExtDeriv I (⋃ (i : ℕ) (_ : (i : ℕ∞) ≤ N), Ai r t₀ i) e θ ∧
        IsEquivariantFormOn I τ e univ ∧
        ∀ i ≤ N, normOn (Ai r t₀ i) e ≤ ENNReal.ofReal (C' * B * 𝓉 t₀ i) := by
  obtain ⟨K, hK, hcorr⟩ := exists_correction h.ne_one
  have hC := h.nonneg
  -- the constants for the corrected forms
  set D := 1 + K * (C * 3) * C with hD
  have hD0 : 0 ≤ D := by positivity
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  refine ⟨(2 + 2 * Cr) * ((2 * ((2 : ℕ) : ℝ) + 1) * (((2 : ℝ) ^ 2) ^ |(1 : ℝ)| *
    (D + (3 * D + C * (3 * D))))), by positivity, fun t₀ hR ht₀ N θ B hB hθ hpr => ?_⟩
  have h0 : 0 < t₀ := by linarith [h.pos]
  have hti (i : ℕ) : 4 * R ≤ 𝓉 t₀ i := hR.trans (t_ge h0 i)
  have hinv (i : ℕ) (γ : Γ) : MapsTo (fun x : M => γ • x) (Ai r t₀ i) (Ai r t₀ i) :=
    mapsTo_Ann I hrΓ _ _ γ
  have hex (i : ℕ) : ∃ e : Form I M ℂ n, i ≤ N → MHasWeakExtDeriv I (Ai r t₀ i) e θ ∧
      IsEquivariantFormOn I τ e univ ∧ normOn (Ai r t₀ i) e ≤ ENNReal.ofReal (B * 𝓉 t₀ i) := by
    by_cases hi : i ≤ N
    · obtain ⟨e, he⟩ := (hpr i hi).exists_equivariant hΓ (hinv i) (hθ i hi)
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose e he using hex
  have a1 (i : ℕ) : Ann r (1 * 𝓉 t₀ i) (4 * 𝓉 t₀ i) ⊆ Ai r t₀ i :=
    Ann_mono r (by linarith [t_pos h0 i]) le_rfl
  have a2 (i : ℕ) : Ann r (1 * 𝓉 t₀ i) (4 * 𝓉 t₀ i) ⊆ Ai r t₀ (i + 1) :=
    Ann_mono r (by rw [t_succ]; linarith) (by rw [t_succ]; linarith [t_pos h0 i])
  have hin (i : ℕ) (hi : i ≤ N) : InL2 (Ai r t₀ i) (e i) :=
    inL2_of_lt_top (he i hi).1 ((he i hi).2.2.trans_lt ENNReal.ofReal_lt_top)
  -- the differences on the overlaps
  have hdn (i : ℕ) (hi : i < N) : normOn (Ann r (1 * 𝓉 t₀ i) (4 * 𝓉 t₀ i)) (e i - e (i + 1)) ≤
      ENNReal.ofReal (3 * B * 𝓉 t₀ i) := by
    have hi0 := t_pos h0 i
    refine (normOn_sub_le ((hin i hi.le).mono (a1 i)).aestronglyMeasurable
      ((hin (i + 1) hi).mono (a2 i)).aestronglyMeasurable).trans ((add_le_add
        ((normOn_mono (a1 i) _).trans (he i hi.le).2.2)
          ((normOn_mono (a2 i) _).trans (he (i + 1) hi).2.2)).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hB (t_pos h0 _).le), t_succ]
    congr 1
    ring
  have hdc (i : ℕ) (hi : i < N) : Cl I τ (Ann r (1 * 𝓉 t₀ i) (4 * 𝓉 t₀ i)) (e i - e (i + 1)) := by
    refine ⟨fun γ x _ => ?_, ((hin i hi.le).mono (a1 i)).sub ((hin (i + 1) hi).mono (a2 i)),
      (((he i hi.le).1.mono (a1 i) (isOpen_Ann r _ _)).sub ((he (i + 1) hi).1.mono (a2 i)
        (isOpen_Ann r _ _))).congr (fun _ _ => rfl) fun _ _ => sub_self _⟩
    rw [← twistedPullbackₗ_apply, map_sub, Pi.sub_apply, Pi.sub_apply, twistedPullbackₗ_apply,
      twistedPullbackₗ_apply, (he i hi.le).2.1 γ x (mem_univ x),
      (he (i + 1) hi).2.1 γ x (mem_univ x)]
  have hcn (i : ℕ) (hi : i < N) : ‖pair (m (𝓉 t₀ i) : Form I M ℂ n) (e i - e (i + 1))‖ ≤
      C * 3 * B * 𝓉 t₀ i ^ (1 - p) := by
    have hi0 := t_pos h0 i
    have b1 := (h.enorm_pair_le (t := 𝓉 t₀ i) (by linarith [hti i, h.pos]) (by linarith)
      (by linarith) (hdc i hi)).trans (mul_le_mul_right (hdn i hi) _)
    rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm] at b1
    refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 b1).trans_eq ?_
    rw [sub_eq_add_neg, Real.rpow_add hi0, Real.rpow_one]
    ring
  obtain ⟨c', hc', hcb⟩ := hcorr t₀ h0 N _ (C * 3 * B) (by positivity) hcn
  obtain ⟨e', h1, h2, h3⟩ := h.telescope hΓ hrΓ hCr hr hR ht₀ (J := N) (e := e) (c' := c')
    (fun i hi => hθ i (Nat.cast_le.1 hi)) (fun i hi => (he i (Nat.cast_le.1 hi)).1)
    (fun i hi => (he i (Nat.cast_le.1 hi)).2.1)
    (fun i hi => (he i (Nat.cast_le.1 hi)).2.2.trans_lt ENNReal.ofReal_lt_top)
    (fun i hi => hc' i (Nat.cast_lt.1 hi))
  refine ⟨e', h1, h2, fun i hi => (h3 i (Nat.cast_le.2 hi)).trans ?_⟩
  have hwA (i : ℕ) : Cl I τ (Ai r t₀ i) w := h.closed _ _ (by linarith [hti i, h.pos])
  -- the corrected forms
  have hxn (j : ℕ) (hj : j ≤ N) : normOn (Ai r t₀ j) (e j - c' j • w) ≤
      ENNReal.ofReal (D * B * 𝓉 t₀ j) := by
    have hj0 := t_pos h0 j
    refine (normOn_sub_le (hin j hj).aestronglyMeasurable ((hwA j).smul _).aesm).trans ?_
    rw [normOn_smul, ← ofReal_norm]
    have b1 : normOn (Ai r t₀ j) w ≤ ENNReal.ofReal (C * 𝓉 t₀ j ^ p) :=
      (normOn_mono (Ann_mono r (by linarith) (by linarith)) w).trans (h.norm_w _ (hti j))
    refine (add_le_add (he j hj).2.2 (mul_le_mul' (ENNReal.ofReal_le_ofReal (hcb j hj))
      b1)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have b2 : 𝓉 t₀ j ^ (1 - p) * 𝓉 t₀ j ^ p = 𝓉 t₀ j := by
      rw [← Real.rpow_add hj0, sub_add_cancel, Real.rpow_one]
    rw [hD]
    linear_combination (K * (C * 3 * B) * C) * b2
  have hO (j : ℕ) : Oi r t₀ j ⊆ Ann r (1 * 𝓉 t₀ j) (4 * 𝓉 t₀ j) := by
    have q1 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have q2 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hj := t_pos h0 j
    exact Ann_mono r (by nlinarith) (by nlinarith)
  have hfin := telescoping_sum_le h0 hCr (ρ := 1) (D₁ := D * B) (D₂ := 3 * D * B) (D₃ := C)
    (by positivity) (by positivity) hC (J := N)
    (x := fun j => normOn (Ai r t₀ j) (e j - c' j • w))
    (y := fun j => normOn (Oi r t₀ j) ((e j - c' j • w) - (e (j + 1) - c' (j + 1) • w)))
    (y' := fun j => normOn (Ann r (1 * 𝓉 t₀ j) (4 * 𝓉 t₀ j)) (e j - e (j + 1)))
    (fun j hj => by rw [Real.rpow_one]; exact hxn j (Nat.cast_le.1 hj)) (fun j hj => ?_)
    (fun j hj => ?_) i
  · refine hfin.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [Real.rpow_one]
    ring
  · have hj := Nat.cast_lt.1 hj
    have hj0 := t_pos h0 j
    have b1 : InL2 (Ai r t₀ j) (e j - c' j • w) := (hin j hj.le).sub ((hwA j).smul (c' j)).2.1
    have b2 : InL2 (Ai r t₀ (j + 1)) (e (j + 1) - c' (j + 1) • w) :=
      (hin (j + 1) hj).sub ((hwA (j + 1)).smul (c' (j + 1))).2.1
    rw [Real.rpow_one]
    refine (normOn_sub_le (b1.mono ((hO j).trans (a1 j))).aestronglyMeasurable
      (b2.mono ((hO j).trans (a2 j))).aestronglyMeasurable).trans ((add_le_add
        ((normOn_mono ((hO j).trans (a1 j)) _).trans (hxn j hj.le))
          ((normOn_mono ((hO j).trans (a2 j)) _).trans (hxn (j + 1) hj))).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (t_pos h0 _).le), t_succ]
    congr 1
    ring
  · have hj := Nat.cast_lt.1 hj
    have hj0 := t_pos h0 j
    rw [Real.rpow_one]
    refine (hdn j hj).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 3 * B * 𝓉 t₀ j * 1 ≤ 3 * B * 𝓉 t₀ j * D := by gcongr
    linarith

/-! ### Closed forms near infinity: Lemma 5.15 -/

section near

variable (hrc : ∀ R, ∃ S, IsCompact S ∧ {x | r x < R} ⊆ S)

include hCr hr in
/-- A form that is locally in `L²` on all the `A_i`. -/
theorem locMemLpFormOn_of_Ai {t₀ : ℝ} (h0 : 0 < t₀) (ht₀ : 200 * Cr ≤ t₀) {S : Set M}
    (hS : IsClosed S) (hSr : {x | r x < t₀} ⊆ S) {e : Form I M ℂ n}
    (h : ∀ i, InL2 (Ai r t₀ i) e) : LocMemLpFormOn I e 2 (riemannianVolume I M) (univ \ S) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  refine .of_locally (fun x hx => ?_) (isOpen_univ.sdiff hS)
  obtain ⟨i, -, -, hi⟩ := exists_mem_Ai hCr hr h0 ht₀ (not_lt.1 fun h => hx.2 (hSr h))
  exact ⟨_, (isOpen_Ai r t₀ i).mem_nhds hi, (h i).locMemLpFormOn.mono inter_subset_left⟩

include hCr hr hrc in
/-- The beginning of the proof of Lemma 5.15: a closed form near infinity is on every `A_i` exact up
to a multiple `c w'`, with the same `c` for all `i`. -/
theorem Ends.exists_coefficient {p R C : ℝ} {w : Form I M ℂ q}
    {m : ℝ → LpForm I ℂ q 2 (riemannianVolume I M)} (h : Ends τ r p R C w m) {θ : Form I M ℂ q}
    {R₂ : ℝ} (hθ : ∀ u v, R₂ ≤ u → Cl I τ (Ann r u v) θ) (R₃ : ℝ) :
    ∃ (c : ℂ) (t₀ : ℝ) (S : Set M), R₃ ≤ t₀ ∧ 0 < t₀ ∧ 200 * Cr ≤ t₀ ∧ IsCompact S ∧
      {x | r x < t₀} ⊆ S ∧ (∀ᶠ t in atTop, pair (m t : Form I M ℂ q) θ = c) ∧
        ∀ i, Cl I τ (Ai r t₀ i) (θ - c • w) ∧ ∃ B < ⊤, HasPrimitive (Ai r t₀ i) B (θ - c • w) := by
  set t₀ := max (max R₃ (200 * Cr)) (max (4 * R) (4 * R₂))
  have b1 : R₃ ≤ t₀ := (le_max_left _ _).trans (le_max_left _ _)
  have b2 : 200 * Cr ≤ t₀ := (le_max_right _ _).trans (le_max_left _ _)
  have b3 : 4 * R ≤ t₀ := (le_max_left _ _).trans (le_max_right _ _)
  have b4 : 4 * R₂ ≤ t₀ := (le_max_right _ _).trans (le_max_right _ _)
  have h0 : 0 < t₀ := by linarith [h.pos]
  obtain ⟨S, hS, hSr⟩ := hrc t₀
  have hc (t : ℝ) (ht : t₀ ≤ t) : pair (m t : Form I M ℂ q) θ = pair (m t₀ : Form I M ℂ q) θ :=
    h.indep t (by linarith [h.pos]) t₀ (by linarith [h.pos]) t₀ (3 * t) ht le_rfl le_rfl
      (by linarith) θ (hθ _ _ (by linarith))
  refine ⟨pair (m t₀ : Form I M ℂ q) θ, t₀, S, b1, h0, b2, hS, hSr,
    (eventually_ge_atTop t₀).mono hc, fun i => ?_⟩
  have hi := t_ge h0 i
  have h1 := hθ (1 / 4 * 𝓉 t₀ i) (8 * 𝓉 t₀ i) (by linarith)
  have h2 := h.split _ (by linarith) θ h1
  rw [hc _ hi] at h2
  exact ⟨(hθ _ _ (by linarith)).sub ((h.closed _ _ (by linarith [h.pos])).smul _), _,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1.2.1.normOn_lt_top, h2⟩

include hΓ hrΓ hCr hr hrc in
/-- **Lemma 5.15**, in positive degree: a closed form near infinity is exact up to a multiple
`c w'`, with `c = m'(θ)`. -/
theorem Ends.exact_near_infinity {p R C p' R₁ C₁ : ℝ} {w : Form I M ℂ n} {w' : Form I M ℂ (n + 1)}
    {m : ℝ → LpForm I ℂ n 2 (riemannianVolume I M)}
    {m' : ℝ → LpForm I ℂ (n + 1) 2 (riemannianVolume I M)} (h : Ends τ r p R C w m)
    (h' : Ends τ r p' R₁ C₁ w' m') {θ : Form I M ℂ (n + 1)} {R₂ : ℝ}
    (hθ : ∀ u v, R₂ ≤ u → Cl I τ (Ann r u v) θ) :
    ∃ (c : ℂ) (S : Set M) (hS : IsCompact S),
      (∀ᶠ t in atTop, pair (m' t : Form I M ℂ (n + 1)) θ = c) ∧
        θ - c • w' ∈ LpForm.locExact I ℂ (riemannianVolume I M) ℂ
          (isOpen_univ.sdiff hS.isClosed) (n + 1) := by
  obtain ⟨c, t₀, S, hR, h0, ht₀, hS, hSr, hc, hA⟩ := h'.exists_coefficient hCr hr hrc hθ (4 * R)
  have hinv (i : ℕ) (γ : Γ) : MapsTo (fun x : M => γ • x) (Ai r t₀ i) (Ai r t₀ i) :=
    mapsTo_Ann I hrΓ _ _ γ
  have hex (i : ℕ) : ∃ e : Form I M ℂ n, MHasWeakExtDeriv I (Ai r t₀ i) e (θ - c • w') ∧
      IsEquivariantFormOn I τ e univ ∧ normOn (Ai r t₀ i) e < ⊤ := by
    obtain ⟨B, hB, hi⟩ := (hA i).2
    obtain ⟨e, h1, h2, h3⟩ := hi.exists_equivariant hΓ (hinv i) (hA i).1.1
    exact ⟨e, h1, h2, h3.trans_lt hB⟩
  choose e he1 he2 he3 using hex
  -- the correction, from below
  obtain ⟨e', h1, -, h3⟩ := h.telescope hΓ hrΓ hCr hr hR ht₀ (J := ⊤) (θ := θ - c • w') (e := e)
    (c' := fun i => -∑ j ∈ Finset.range i, pair (m (𝓉 t₀ j) : Form I M ℂ n) (e j - e (j + 1)))
    (fun i _ => (hA i).1.1) (fun i _ => he1 i) (fun i _ => he2 i) (fun i _ => he3 i)
    (fun i _ => by rw [Finset.sum_range_succ]; ring)
  have hsub : univ \ S ⊆ ⋃ (i : ℕ) (_ : (i : ℕ∞) ≤ ⊤), Ai r t₀ i := fun x hx => by
    obtain ⟨i, -, -, hi⟩ := exists_mem_Ai hCr hr h0 ht₀ (not_lt.1 fun h => hx.2 (hSr h))
    exact mem_iUnion₂.2 ⟨i, le_top, hi⟩
  refine ⟨c, S, hS, hc, locMemLpFormOn_of_Ai hCr hr h0 ht₀ hS.isClosed hSr fun i => (hA i).1.2.1,
    e', locMemLpFormOn_of_Ai hCr hr h0 ht₀ hS.isClosed hSr fun i => ?_,
      h1.mono hsub (isOpen_univ.sdiff hS.isClosed)⟩
  refine inL2_of_lt_top (h1.mono (V := Ai r t₀ i) (subset_iUnion₂_of_subset i le_top subset_rfl)
    (isOpen_Ai r t₀ i)) ((h3 i le_top).trans_lt ?_)
  have hwA (i : ℕ) : Cl I τ (Ai r t₀ i) w := h.closed _ _ (by linarith [t_ge h0 i, h.pos])
  have hx (j : ℕ) (d : ℂ) : InL2 (Ai r t₀ j) (e j - d • w) :=
    (inL2_of_lt_top (he1 j) (he3 j)).sub ((hwA j).smul d).2.1
  have q1 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have q2 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2 fun j _ => ?_)
  have hj := t_pos h0 j
  simp only [le_top, ite_true, ENat.natCast_lt_top]
  refine ENNReal.add_lt_top.2 ⟨(hx j _).normOn_lt_top, ENNReal.add_lt_top.2 ⟨?_,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)⟩⟩
  · exact InL2.normOn_lt_top (((hx j _).mono (Ann_mono r (by nlinarith) (by nlinarith))).sub
      ((hx (j + 1) _).mono (Ann_mono r (by rw [t_succ]; nlinarith) (by rw [t_succ]; nlinarith))))
  · exact InL2.normOn_lt_top (((inL2_of_lt_top (he1 j) (he3 j)).mono
      (Ann_mono r (by linarith) le_rfl)).sub ((inL2_of_lt_top (he1 (j + 1)) (he3 (j + 1))).mono
        (Ann_mono r (by rw [t_succ]; linarith) (by rw [t_succ]; linarith))))

include hCr hr hrc in
/-- **Lemma 5.15** in degree 0: a closed function near infinity is a multiple of `w'`. -/
theorem Ends.eq_near_infinity {p' R₁ C₁ : ℝ} {w' : Form I M ℂ 0}
    {m' : ℝ → LpForm I ℂ 0 2 (riemannianVolume I M)} (h' : Ends τ r p' R₁ C₁ w' m')
    {θ : Form I M ℂ 0} {R₂ : ℝ} (hθ : ∀ u v, R₂ ≤ u → Cl I τ (Ann r u v) θ) :
    ∃ (c : ℂ) (S : Set M) (hS : IsCompact S),
      (∀ᶠ t in atTop, pair (m' t : Form I M ℂ 0) θ = c) ∧
        θ - c • w' ∈ LpForm.locExact I ℂ (riemannianVolume I M) ℂ
          (isOpen_univ.sdiff hS.isClosed) 0 := by
  obtain ⟨c, t₀, S, -, h0, ht₀, hS, hSr, hc, hA⟩ := h'.exists_coefficient hCr hr hrc hθ 0
  refine ⟨c, S, hS, hc, ?_⟩
  have h1 (i : ℕ) : ∀ᵐ x ∂riemannianVolume I M, x ∈ Ai r t₀ i → (θ - c • w') x = 0 :=
    let ⟨_, _, h⟩ := (hA i).2
    h
  refine LpForm.mem_locExact_zero_iff.2 ?_
  filter_upwards [ae_all_iff.2 h1] with x hx hxS
  obtain ⟨i, -, -, hi⟩ := exists_mem_Ai hCr hr h0 ht₀ (not_lt.1 fun h => hxS.2 (hSr h))
  exact hx i hi

end near

end glue

end Sen5

end LeanBridge
