/-
Context (true and complete): pure mathematics (L² forms on Riemannian manifolds, Hodge theory, in
Lean 4). Nothing here concerns cryptography or security.

Claim 1.6, part 6: Step 2 in the proof of Theorem 5.2 (b) of the paper on Sen's conjecture, for the
balls `M(s)`, the interior of `{r < s}`.

* `Tame r θ`: the form `θ` has on `M(s)` a primitive of norm `≤ C s`, for all large `s`.
* `tame_of_ex`: this is true for an exact form with compact support. In the paper this is the case
  `[φ] = 0` in `H_c^q` and the case `q = b + 1` together.
* `exists_uniform`: a bound for all closed forms with support in one compact set, from the finite
  dimension of the cohomology (`LpForm.exists_sum_add_extDeriv_of_isCompact`).
-/
import LeanBridge.SenScale.Topology
import LeanCore.SenMain
import Geomlib.Hodge.CompactSupportBasis

open Set Filter MeasureTheory Module Bundle
open LeanCore.Telescope (Ai t_pos t_succ t_ge)
open LeanCore.Sen (Ball)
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

variable {r : M → ℝ}

/-! ### Balls and annuli -/

/-- Every large `s` is `4 t_N` for some `t₀` in a fixed interval. -/
theorem exists_scale {R s : ℝ} (hR : 0 < R) (hs : 4 * R ≤ s) :
    ∃ (t₀ : ℝ) (N : ℕ), R ≤ t₀ ∧ t₀ < 2 * R ∧ s = 4 * 𝓉 t₀ N := by
  obtain ⟨h1, h2⟩ := LeanCore.Telescope.idx_ge (a := 1) (ρ := s / 4) hR one_pos (by linarith)
  set N := LeanCore.Telescope.idx R 1 (s / 4)
  have h3 : (0 : ℝ) < 2 ^ N := by positivity
  rw [LeanCore.Telescope.t] at h1 h2
  refine ⟨s / 4 / 2 ^ N, N, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ h3]
    linarith
  · rw [div_lt_iff₀ h3]
    rw [pow_succ] at h2
    linarith
  · rw [LeanCore.Telescope.t]
    field_simp

section ball

variable {Cr : ℝ} (hCr : 0 ≤ Cr) (hr : ∀ x y, |r x - r y| ≤ Cr * (1 + dist x y))

include hCr hr in
theorem mem_Ball_of_near {x : M} {v : ℝ} (hv : r x + 2 * Cr < v) : x ∈ Ball r v := by
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [eventually_near hCr hr x] with y hy
  rw [abs_le] at hy
  exact show r y < v by linarith

include hCr hr in
/-- The ball `M(4 t_N)` is covered by a small ball and by the `A_i`, `i ≤ N`. -/
theorem Ball_subset {t₀ ρ : ℝ} (h0 : 0 < t₀) (ht₀ : 200 * Cr ≤ t₀) (hρ : t₀ + 2 * Cr < ρ) (N : ℕ) :
    Ball r (4 * 𝓉 t₀ N) ⊆ Ball r ρ ∪ ⋃ i ∈ Finset.range (N + 1), Ai r t₀ i := by
  intro x hx
  rcases lt_or_ge (r x) t₀ with h | h
  · exact .inl (mem_Ball_of_near hCr hr (by linarith))
  · obtain ⟨i, h1, h2, h3⟩ := exists_mem_Ai hCr hr h0 ht₀ h
    have hx' := LeanCore.Sen.lt_of_mem_Ball hx
    have h4 : i < N + 2 := (t_lt_iff h0).1 (by linarith)
    refine .inr (mem_iUnion₂.2 ?_)
    by_cases h5 : i = N + 1
    · refine ⟨N, by simp, mem_interior_iff_mem_nhds.2 ?_⟩
      filter_upwards [eventually_near hCr hr x, mem_interior_iff_mem_nhds.1 hx] with y hy hy'
      rw [abs_le] at hy
      rw [h5, t_succ] at h1
      have := t_ge h0 N
      exact ⟨by linarith, hy'⟩
    · exact ⟨i, Finset.mem_range.2 (by omega), h3⟩

theorem sum_t_le {t₀ B : ℝ} (h0 : 0 < t₀) (hB : 0 ≤ B) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), ENNReal.ofReal (B * 𝓉 t₀ i) ≤
      ENNReal.ofReal (2 * B * 𝓉 t₀ N) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_nonneg hB (t_pos h0 0).le
    linarith
  | succ N ih =>
    have := mul_nonneg hB (t_pos h0 N).le
    have h1 := mul_nonneg hB (t_pos h0 (N + 1)).le
    rw [Finset.sum_range_succ]
    refine (add_le_add ih le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by linarith) h1, t_succ]
    exact ENNReal.ofReal_le_ofReal (by linarith)

include hCr hr in
/-- The norm over a ball, from the norms over the annuli. -/
theorem normOn_Ball_le {t₀ ρ B : ℝ} (h0 : 0 < t₀) (ht₀ : 200 * Cr ≤ t₀) (hρ : t₀ + 2 * Cr < ρ)
    (hB : 0 ≤ B) {N : ℕ} {u : Form I M ℂ n}
    (h : ∀ i ≤ N, normOn (Ai r t₀ i) u ≤ ENNReal.ofReal (B * 𝓉 t₀ i)) :
    normOn (Ball r (4 * 𝓉 t₀ N)) u ≤
      normOn (Ball r ρ) u + ENNReal.ofReal (2 * B * 𝓉 t₀ N) :=
  (normOn_mono (Ball_subset hCr hr h0 ht₀ hρ N) u).trans ((normOn_union_le _ _ u).trans
    (add_le_add le_rfl ((normOn_biUnion_le _ _ u).trans ((Finset.sum_le_sum fun i hi =>
      h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).trans (sum_t_le h0 hB N)))))

omit [BorelSpace M] in
include hCr hr in
/-- `r` is bounded on compact sets. -/
theorem exists_lt_of_isCompact {S : Set M} (hS : IsCompact S) : ∃ R > 0, ∀ x ∈ S, r x < R := by
  rcases isEmpty_or_nonempty M with h | ⟨⟨x₀⟩⟩
  · exact ⟨1, one_pos, fun x => (h.false x).elim⟩
  · obtain ⟨D, hD⟩ := hS.isBounded.subset_closedBall x₀
    refine ⟨|r x₀| + Cr * (1 + |D|) + 1, by positivity, fun x hx => ?_⟩
    have h1 := (abs_le.1 (hr x x₀)).2
    have h2 : dist x x₀ ≤ |D| := (Metric.mem_closedBall.1 (hD hx)).trans (le_abs_self D)
    have h3 := mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) h2) hCr
    linarith [le_abs_self (r x₀)]

include hCr hr in
/-- Equality near infinity, with the function `r`. -/
theorem EqInf.exists_radius {θ θ' : Form I M ℂ q} (h : EqInf θ θ') :
    ∃ R > 0, ∀ᵐ x ∂riemannianVolume I M, R ≤ r x → θ x = θ' x := by
  obtain ⟨S, h1, h2⟩ := h
  obtain ⟨R, hR, h3⟩ := exists_lt_of_isCompact hCr hr h1
  exact ⟨R, hR, h2.mono fun x hx hxR => hx fun h => (h3 x h).not_ge hxR⟩

end ball

/-! ### Exact forms with compact support -/

/-- **Tame forms**: `θ` has on every large ball `M(s)` a primitive with norm `≤ C s`. In degree 0
this means `θ = 0`. -/
def Tame (r : M → ℝ) (θ : Form I M ℂ q) : Prop :=
  ∃ C s₀ : ℝ, 0 ≤ C ∧ 0 < s₀ ∧ ∀ s ≥ s₀, HasPrimitive (Ball r s) (ENNReal.ofReal (C * s)) θ

/-- Up to a closed form on `M`, the norm of `w` on the annuli is at most linear in `t`. -/
def LinearMod (r : M → ℝ) (w : Form I M ℂ q) : Prop :=
  ∃ G : Form I M ℂ q, LocMemLpFormOn I G 2 (riemannianVolume I M) univ ∧
    MHasWeakExtDeriv I univ G (0 : Form I M ℂ (q + 1)) ∧ ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧
      ∀ t ≥ R, normOn (Ann r (1 / 4 * t) (8 * t)) (w - G) ≤ ENNReal.ofReal (C * t)

variable {Γ : Type*} [Group Γ] [MulAction Γ M] {τ : Γ →* (ℂ →L[ℂ] ℂ)}

/-- This is true for a generator at infinity with an exponent `p ≤ 1`. -/
theorem Ends.linearMod {p R C : ℝ} {w : Form I M ℂ n}
    {m : ℝ → LpForm I ℂ n 2 (riemannianVolume I M)} (h : Ends τ r p R C w m) (hp : p ≤ 1) :
    LinearMod r w := by
  have hR := h.pos
  refine ⟨0, .zero, .zero isOpen_univ, max (4 * R) 1, C, by positivity, h.nonneg, fun t ht => ?_⟩
  rw [sub_zero]
  refine (h.norm_w t ((le_max_left _ _).trans ht)).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left ?_ h.nonneg))
  exact (Real.rpow_le_rpow_of_exponent_le ((le_max_right _ _).trans ht) hp).trans_eq
    (Real.rpow_one t)

/-- It is also true for a form that is equal near infinity to a closed form on `M`. -/
theorem EqInf.linearMod {Cr : ℝ} (hCr : 0 ≤ Cr) (hr : ∀ x y, |r x - r y| ≤ Cr * (1 + dist x y))
    {K w : Form I M ℂ q} (h : EqInf K w) (hK : Gl I τ K) : LinearMod r w := by
  obtain ⟨R, hR, h1⟩ := h.exists_radius hCr hr
  refine ⟨K, hK.2.1, hK.2.2, 4 * R, 0, by linarith, le_rfl, fun t ht => ?_⟩
  rw [normOn_congr (isOpen_Ann r _ _).measurableSet (v := 0) (h1.mono fun x hx hxt => ?_),
    normOn_zero]
  · exact zero_le
  · rw [Pi.sub_apply, hx (by linarith [(mem_Ann hxt).1]), sub_self, Pi.zero_apply]

/-- A form in `L²_loc` is in `L²` on every set that is contained in a compact set. -/
theorem inL2_of_locMem {θ : Form I M ℂ q}
    (h : LocMemLpFormOn I θ 2 (riemannianVolume I M) univ) {U S : Set M} (hS : IsCompact S)
    (hUS : U ⊆ S) : InL2 U θ :=
  (h S (subset_univ S) hS).mono_measure (Measure.restrict_mono hUS le_rfl)

section coarse

variable [IsRiemannianManifold I M] [ContMDiffConstSMul I ∞ Γ M] [Finite Γ]
  (hΓ : IsIsometricAction I (riemannianVolume I M) τ)
  (hrΓ : ∀ (γ : Γ) x, r (γ • x) = r x) {Cr : ℝ} (hCr : 0 ≤ Cr)
  (hr : ∀ x y, |r x - r y| ≤ Cr * (1 + dist x y))
  (hrc : ∀ R, ∃ S, IsCompact S ∧ {x | r x < R} ⊆ S)

include hΓ hrΓ hCr hr hrc in
/-- **Lemma 5.15** in all degrees: if there are generators in every degree, then a closed form near
infinity is exact up to a multiple of the generator. -/
theorem near_infinity (hE : ∀ q, ∃ (p R C : ℝ) (w : Form I M ℂ q)
      (m : ℝ → LpForm I ℂ q 2 (riemannianVolume I M)), Ends τ r p R C w m)
    {p R C : ℝ} {w : Form I M ℂ q} {m : ℝ → LpForm I ℂ q 2 (riemannianVolume I M)}
    (h : Ends τ r p R C w m) {θ : Form I M ℂ q} {R₂ : ℝ}
    (hθ : ∀ u v, R₂ ≤ u → Cl I τ (Ann r u v) θ) :
    ∃ (c : ℂ) (S : Set M) (hS : IsCompact S),
      (∀ᶠ t in atTop, pair (m t : Form I M ℂ q) θ = c) ∧
        θ - c • w ∈ LpForm.locExact I ℂ (riemannianVolume I M) ℂ
          (isOpen_univ.sdiff hS.isClosed) q := by
  cases q with
  | zero => exact h.eq_near_infinity hCr hr hrc hθ
  | succ n =>
    obtain ⟨_, _, _, _, _, h'⟩ := hE n
    exact h'.exact_near_infinity hΓ hrΓ hCr hr hrc h hθ

include hΓ hrΓ hCr hr hrc in
/-- **An exact form with compact support is tame.** A primitive `e` is closed near infinity, so
there `e = c w + du`. After subtraction of `du`, and of a closed form if the norm of `w` is too
large, the norm of the primitive on the annuli is `≤ C t`. -/
theorem tame_of_ex (hE : ∀ q, ∃ (p R C : ℝ) (w : Form I M ℂ q)
      (m : ℝ → LpForm I ℂ q 2 (riemannianVolume I M)), Ends τ r p R C w m ∧ LinearMod r w)
    {φ : Form I M ℂ q} (hφ : Gl I τ φ) (hφ' : Ex φ) (h0 : EqInf φ 0) : Tame r φ := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  cases q with
  | zero => exact ⟨0, 1, le_rfl, one_pos, fun s _ => (LpForm.mem_locExact_zero_iff.1 hφ').mono
      fun x hx _ => hx (mem_univ x)⟩
  | succ n =>
    have := Fintype.ofFinite Γ
    obtain ⟨-, e₀, he₀, hd₀⟩ := hφ'
    obtain ⟨R₀, hR₀, h1⟩ := h0.exists_radius hCr hr
    -- an equivariant primitive
    set e := equivariantMean I τ e₀
    have he : LocMemLpFormOn I e 2 (riemannianVolume I M) univ :=
      he₀.equivariantMean hμ subset_rfl isOpen_univ (fun _ => mapsTo_univ _ _) one_le_two
    have hd : MHasWeakExtDeriv I univ e φ := (hd₀.equivariantMean (τ := τ)
      fun _ => mapsTo_univ _ _).congr (fun _ _ => rfl) fun x hx =>
        equivariantMean_eq fun γ => hφ.1 γ x hx
    have hcl (u v : ℝ) (hu : R₀ ≤ u) : Cl I τ (Ann r u v) e := by
      obtain ⟨S, hS, hSr⟩ := hrc v
      refine ⟨isEquivariantFormOn_equivariantMean τ e₀ _, inL2_of_locMem he hS fun x hx =>
        hSr (mem_Ann hx).2, (hd.congr_ae hμ subset_rfl (Eventually.of_forall fun _ _ => rfl)
          (Eventually.of_forall fun _ _ => rfl)).mono (subset_univ _) (isOpen_Ann r u v)
            |>.congr_ae hμ (subset_univ _) (Eventually.of_forall fun _ _ => rfl)
              (h1.mono fun x hx hxA => hx (hu.trans (mem_Ann hxA).1.le))⟩
    obtain ⟨p, R, C, w, m, hw, G, hG1, hG2, R', C', hR', hC', hG3⟩ := hE n
    obtain ⟨c, S, hS, -, h2⟩ := near_infinity hΓ hrΓ hCr hr hrc
      (fun q => let ⟨p, R, C, w, m, h, _⟩ := hE q; ⟨p, R, C, w, m, h⟩) hw hcl
    -- a primitive that is equal to `c w` near infinity
    obtain ⟨e₁, a1, a2, a3⟩ : ∃ e₁ : Form I M ℂ n, MHasWeakExtDeriv I univ e₁ φ ∧
        LocMemLpFormOn I e₁ 2 (riemannianVolume I M) univ ∧ EqInf e₁ (c • w) := by
      cases n with
      | zero => exact ⟨e, hd, he, S, hS, (LpForm.mem_locExact_zero_iff.1 h2).mono fun x hx hxS =>
          sub_eq_zero.1 (hx ⟨mem_univ x, hxS⟩)⟩
      | succ k =>
        obtain ⟨b1, u, b2, b3⟩ := h2
        obtain ⟨v', u', b4, -, b5, S', b6, -, -, b7⟩ :=
          b3.exists_extension isOpen_univ hS (subset_univ S) b2 b1
        refine ⟨e - u', (hd.sub b4.weak_dd).congr (fun _ _ => rfl) fun _ _ => sub_zero _,
          he.sub b5, S', b6, Eventually.of_forall fun x hx => ?_⟩
        rw [Pi.sub_apply, (b7 x hx).2, Pi.sub_apply, sub_sub_cancel]
    have a4 : MHasWeakExtDeriv I univ (e₁ - c • G) φ :=
      (a1.sub (hG2.const_smul c)).congr (fun _ _ => rfl) fun x _ => by
        rw [Pi.zero_apply, smul_zero, sub_zero]
    have a5 := a3.sub (EqInf.refl (c • G))
    rw [← smul_sub] at a5
    obtain ⟨R₁, hR₁, h3⟩ := a5.exists_radius hCr hr
    -- the radius of the core
    set ρ := max (max R' (200 * Cr)) (2 * R₁)
    have c1 : R' ≤ ρ := (le_max_left _ _).trans (le_max_left _ _)
    have c2 : 200 * Cr ≤ ρ := (le_max_right _ _).trans (le_max_left _ _)
    have c3 : 2 * R₁ ≤ ρ := le_max_right _ _
    have hρ : 0 < ρ := by linarith
    obtain ⟨S₁, hS₁, hS₁r⟩ := hrc (3 * ρ)
    have hX : normOn (Ball r (3 * ρ)) (e₁ - c • G) < ⊤ :=
      (inL2_of_locMem (a2.sub (hG1.const_smul c)) hS₁ fun x hx =>
        hS₁r (LeanCore.Sen.lt_of_mem_Ball hx)).normOn_lt_top
    set X := (normOn (Ball r (3 * ρ)) (e₁ - c • G)).toReal
    have hX0 : 0 ≤ X := ENNReal.toReal_nonneg
    refine ⟨X / (4 * ρ) + ‖c‖ * C', 4 * ρ, by positivity, by positivity, fun s hs =>
      ⟨e₁ - c • G, a4.mono (subset_univ _) (LeanCore.Sen.isOpen_Ball r s), ?_⟩⟩
    obtain ⟨t₀, N, d1, d2, rfl⟩ := exists_scale hρ hs
    have h0 : 0 < t₀ := hρ.trans_le d1
    refine (normOn_Ball_le hCr hr h0 (c2.trans d1) (ρ := 3 * ρ) (by linarith)
      (B := ‖c‖ * C') (by positivity) fun i _ => ?_).trans ?_
    · have hi := t_ge h0 i
      rw [normOn_congr (isOpen_Ai r t₀ i).measurableSet (h3.mono fun x hx hxi =>
        hx (by linarith [(mem_Ann (r := r) hxi).1])), normOn_smul, mul_assoc,
        ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm]
      exact mul_le_mul_right ((normOn_mono (Ann_mono r (by linarith) (by linarith)) _).trans
        (hG3 _ (by linarith))) _
    · rw [← ENNReal.ofReal_toReal hX.ne, ← ENNReal.ofReal_add hX0
        (by have := t_pos h0 N; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : X ≤ X / (4 * ρ) * (4 * 𝓉 t₀ N) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hs hX0
      have e2 : 0 ≤ ‖c‖ * C' * 𝓉 t₀ N := by have := t_pos h0 N; positivity
      linarith

end coarse

/-! ### A uniform bound -/

theorem _root_.LeanBridge.HasPrimitive.sum {κ : Type*} (s : Finset κ) {U : Set M} (hU : IsOpen U)
    {B : κ → ℝ≥0∞} {θ : κ → Form I M ℂ q} (h : ∀ i ∈ s, HasPrimitive U (B i) (θ i)) :
    HasPrimitive U (∑ i ∈ s, B i) (∑ i ∈ s, θ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact hasPrimitive_zero hU 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The norm of a form in `L²(M)`. -/
theorem normOn_univ_eq {φ : Form I M ℂ q} (h : MemLpForm I φ 2 (riemannianVolume I M)) :
    normOn univ φ = ENNReal.ofReal ‖h.toLp‖ := by
  rw [LpForm.norm_toLp, ENNReal.ofReal_toReal h.memLp_formNorm.eLpNorm_lt_top.ne]
  change eLpNorm _ 2 ((riemannianVolume I M).restrict univ) = _
  rw [Measure.restrict_univ]

/-- **The uniform bound.** Let every closed form `φ` with compact support be tame up to a multiple
of `K`. Then for the forms with support in a fixed compact set the coefficient and the primitive are
bounded by `C ‖φ‖` and `C s ‖φ‖`, with one constant `C`. The condition `δ` is for the case that the
coefficients are zero. -/
theorem exists_uniform [ContMDiffConstSMul I ∞ Γ M] [Finite Γ]
    (hΓ : IsIsometricAction I (riemannianVolume I M) τ)
    {o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}
    (ho : IsOrientationOn I o univ) (hn : n + 1 ≤ finrank ℝ E) {L : Set M} (hL : IsCompact L)
    {δ : Prop} {K : Form I M ℂ (n + 1)} (hT : ∀ φ : Form I M ℂ (n + 1), Gl I τ φ → EqInf φ 0 →
      ∃ c : ℂ, (δ → c = 0) ∧ Tame r (φ - c • K)) :
    ∃ C s₀ : ℝ, 0 ≤ C ∧ 0 < s₀ ∧ ∀ φ : Form I M ℂ (n + 1), Gl I τ φ →
      (∀ᵐ x ∂riemannianVolume I M, x ∉ L → φ x = 0) → ∃ c : ℂ, (δ → c = 0) ∧
        ‖c‖ₑ ≤ ENNReal.ofReal C * normOn univ φ ∧ ∀ s ≥ s₀, HasPrimitive (Ball r s)
          (ENNReal.ofReal (C * s) * normOn univ φ) (φ - c • K) := by
  have hμ := isLocallyHaarOn_riemannianVolume (I := I) (M := M)
  have := Fintype.ofFinite Γ
  obtain ⟨m, x, L', C₁, h1, -, hC₁, h2⟩ := LpForm.exists_sum_add_extDeriv_of_isCompact (𝕜 := ℂ)
    (F := ℂ) ho hn hL (hΓ.invariants 2 (n + 1))
  -- equivariant representatives
  let y : Fin m → Form I M ℂ (n + 1) := fun i => equivariantMean I τ (x i)
  have hy (i : Fin m) : ∀ᵐ z ∂riemannianVolume I M, y i z = x i z := by
    filter_upwards [ae_all_iff.2 (hΓ.mem_invariants_iff_ae.1 (h1 i).1)] with z hz using
      equivariantMean_eq hz
  have hy1 (i : Fin m) : Gl I τ (y i) :=
    gl_equivariantMean ((x i).memLpForm.locMemLpFormOn univ) (h1 i).2.2
  have hy2 (i : Fin m) : EqInf (y i) 0 :=
    ⟨L, hL, (hy i).mp (Eventually.mono (h1 i).2.1 fun z hz h hzL => h.trans (hz hzL))⟩
  choose κ hκ D S hD hS hT' using fun i => hT (y i) (hy1 i) (hy2 i)
  have hD' : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => hD i
  have hκ' : 0 ≤ ∑ i, ‖κ i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hS' : 0 ≤ ∑ i, S i := Finset.sum_nonneg fun i _ => (hS i).le
  refine ⟨C₁ * (1 + ∑ i, D i + ∑ i, ‖κ i‖), 1 + ∑ i, S i, by positivity, by positivity,
    fun φ hφ hφL => ?_⟩
  have hmem : MemLpForm I φ 2 (riemannianVolume I M) := hφ.2.1.memLpForm hL (subset_univ L) hφL
  have hψ := LpForm.coeFn_toLp hmem
  obtain ⟨c, hc, η, -, hg, hη⟩ := h2 hmem.toLp
    (hΓ.mem_invariants_iff_ae.2 fun γ => by
      filter_upwards [hψ, (hΓ.measurePreserving γ).quasiMeasurePreserving.ae hψ] with z a1 a2
      rw [twistedPullback_congr a2, a1, hφ.1 γ z (mem_univ z)])
    (hψ.mp (hφL.mono fun z hz h hzL => h.trans (hz hzL)))
    (hφ.2.2.congr_ae hμ subset_rfl (hψ.mono fun z hz _ => hz.symm)
      (Eventually.of_forall fun _ _ => rfl))
  have hN := normOn_univ_eq hmem
  set B := ‖hmem.toLp‖
  have hB : 0 ≤ B := norm_nonneg _
  refine ⟨∑ i, c i * κ i, fun h => Finset.sum_eq_zero fun i _ => by rw [hκ i h, mul_zero], ?_,
    fun s hs => ?_⟩
  · rw [hN, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans ?_)
    calc ∑ i, ‖c i * κ i‖ ≤ ∑ i, C₁ * B * ‖κ i‖ := Finset.sum_le_sum fun i _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)
      _ = C₁ * (∑ i, ‖κ i‖) * B := by rw [← Finset.mul_sum]; ring
      _ ≤ C₁ * (1 + ∑ i, D i + ∑ i, ‖κ i‖) * B := by gcongr; linarith
  · have hs1 : 1 ≤ s := by linarith
    have hsi (i : Fin m) : S i ≤ s := by
      have := Finset.single_le_sum (fun j _ => (hS j).le) (Finset.mem_univ i)
      linarith
    have hO := LeanCore.Sen.isOpen_Ball r s
    have k1 := HasPrimitive.sum Finset.univ hO fun i _ => (hT' i s (hsi i)).smul (c i)
    have k2 : HasPrimitive (Ball r s) (ENNReal.ofReal (C₁ * B))
        ((hmem.toLp - ∑ i, c i • x i : LpForm I ℂ (n + 1) 2 (riemannianVolume I M)) :
          Form I M ℂ (n + 1)) := by
      refine ⟨η, ((LpForm.mem_graph_extDeriv_iff hμ).1 hg).mono (subset_univ _) hO, ?_⟩
      refine (normOn_mono (subset_univ _) _).trans ?_
      rw [normOn_univ_eq η.memLpForm, LpForm.toLp_coeFn]
      exact ENNReal.ofReal_le_ofReal hη
    refine ((k1.add k2).congr ?_).mono hO subset_rfl ?_
    · filter_upwards [hψ, ae_all_iff.2 hy, LpForm.coeFn_sub hmem.toLp (∑ i, c i • x i),
        LpForm.coeFn_sum Finset.univ fun i => c i • x i,
        ae_all_iff.2 fun i => LpForm.coeFn_smul (c i) (x i)] with z a1 a2 a3 a4 a5 _
      rw [Pi.add_apply, a3, a1, a4, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_smul,
        add_sub_left_comm, ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, a2, a5, smul_sub, smul_smul,
        sub_sub_cancel_left]
    · rw [hN, ← ENNReal.ofReal_mul (by positivity)]
      have k3 : ∑ i, ‖c i‖ₑ * ENNReal.ofReal (D i * s) ≤
          ENNReal.ofReal (∑ i, C₁ * B * (D i * s)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hD i; positivity]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hc i)
          (mul_nonneg (hD i) (by linarith)))
      refine (add_le_add k3 le_rfl).trans ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have k4 : C₁ * B * 1 ≤ C₁ * B * s := by gcongr
      have k5 : 0 ≤ C₁ * B * ((∑ i, ‖κ i‖) * s) := by positivity
      linarith

end Sen5

end LeanBridge
