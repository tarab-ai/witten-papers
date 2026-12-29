/-
Context (true and complete): formal proofs of lemmas in pure mathematics (homological algebra used
for square-integrable harmonic forms on moduli spaces of Higgs bundles).
Nothing here concerns cryptography, code-breaking or security.

Paper: study/note-hausel-all, Section 19.6 (Step 1), **Lemma 19.3**.
  * `lemma_19_3_identities`   the four identities for `k₁`, `j₁'`, `p₁`
  * `j1_bound`                the bound for `j₁` (in the paper: the integral over the cells)
  * `lemma_19_3_bounds`       the bounds (19.8) for `k₁` and `j₁'`, from (19.6), (19.7) and the bound for `j₁`

What is assumed: the bound (19.7) for `k` and the third bound in (19.6) for `μ`; and in `j1_bound` that at
most `M 4^{nj}` cells have a size `s_a` with `2^{-j-1} < s_a/s₊ ≤ 2^{-j}` (the cells have the volume `s_a^{2n+1}` up
to constants, a bounded multiplicity, and lie in a layer of `D × (0,s₊)`, `D ⊂ ℂⁿ`).  For the grid of the paper
`M = 2 #𝒟₀ ≤ C (1 + log(t/r))ⁿ ≤ C L`.

The constant in (19.7) comes from Lemma 16.3 and depends on `β'`; it is not bounded for `β' → 0`.  So the
exponents lie in a fixed interval `[β₀, β₁]`, `0 < β₀`, `β₁ < 1`; the paper uses multiples of `C♭ ε` below `1/2`.
The bound for `p₁` in (19.8) is Lemma 16.3 of the paper without change (`p₁` is not modified), so there is
nothing to prove here.
-/
import LeanCore.Local

set_option linter.unusedSectionVars false

namespace LeanCore

open Finset

section Identities

variable {𝕜 : Type*} [CommRing 𝕜] {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {T : σ → Type*} [∀ a, AddCommGroup (T a)] [∀ a, Module 𝕜 (T a)]
variable {H₁ : Type*} [AddCommGroup H₁] [Module 𝕜 H₁]

/-- the index set `σ` (simplices, exponents, …) with the function `p(I)` only -/
def rkIdx (rk : σ → ℕ) : Idx σ ℕ PUnit.{1} where
  sx := rk
  rk := id
  rk_mono := strictMono_id
  deg _ := 0

theorem str_rkIdx {rk : σ → ℕ} {f : Module.End 𝕜 (∀ a, T a)}
    (h : ∀ a b, cmp f b a ≠ 0 → rk a < rk b) : (rkIdx rk).Str 0 f :=
  fun a b hb => ⟨h a b hb, Subsingleton.elim _ _⟩

variable {rk : σ → ℕ} {δ μ k : Module.End 𝕜 (∀ a, T a)} {p₁ : (∀ a, T a) →ₗ[𝕜] H₁}
  {j₁ : H₁ →ₗ[𝕜] (∀ a, T a)}

/-- `k μ` raises `p(I)` -/
theorem kmu_raises (hk : ∀ a b, cmp k b a ≠ 0 → rk b + 1 = rk a)
    (hμ : ∀ a b, cmp μ b a ≠ 0 → rk a + 2 ≤ rk b) :
    ∀ a b, cmp (k * μ) b a ≠ 0 → rk a < rk b := by
  intro a c h
  obtain ⟨b, h1, h2⟩ := Idx.exists_of_comp (g := k) (f := μ) h
  have := hk b c h1; have := hμ a b h2; omega

theorem muk_raises (hk : ∀ a b, cmp k b a ≠ 0 → rk b + 1 = rk a)
    (hμ : ∀ a b, cmp μ b a ≠ 0 → rk a + 2 ≤ rk b) :
    ∀ a b, cmp (μ * k) b a ≠ 0 → rk a < rk b := by
  intro a c h
  obtain ⟨b, h1, h2⟩ := Idx.exists_of_comp (g := μ) (f := k) h
  have := hμ b c h1; have := hk a b h2; omega

/-- `p₁ f = 0` if `f` raises `p(I)` and `p₁` vanishes for `p(I) > 0` -/
theorem p_raise (hp : ∀ z : ∀ a, T a, (∀ a, rk a = 0 → z a = 0) → p₁ z = 0)
    {f : Module.End 𝕜 (∀ a, T a)} (h : ∀ a b, cmp f b a ≠ 0 → rk a < rk b) (z : ∀ a, T a) :
    p₁ (f z) = 0 := by
  refine hp _ fun b hb => ?_
  rw [apply_eq_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  have : cmp f b a = 0 := by by_contra h0; have := h a b h0; omega
  rw [this, LinearMap.zero_apply]

/-- **Lemma 19.3, the identities.**  `D_𝖤 = δ + μ`, `D_𝖤² = 0 = δ²`; `δ` raises `p(I)` by `1`, `μ` by at
least `2`, `k` lowers it by `1`; `δ k + k δ = 1 - j₁ p₁`, `p₁ j₁ = 1`, and `p₁` vanishes for `p(I) > 0`.
With `𝖷 = 1 + k μ`, `k₁ = 𝖷⁻¹ k`, `j₁' = 𝖷⁻¹ j₁`:
`D_𝖤 k₁ + k₁ D_𝖤 = 1 - j₁' p₁`, `D_𝖤 j₁' = 0`, `p₁ D_𝖤 = 0`, `p₁ j₁' = 1`. -/
theorem lemma_19_3_identities (hD : (δ + μ) * (δ + μ) = 0) (hδ2 : δ * δ = 0)
    (hδ : ∀ a b, cmp δ b a ≠ 0 → rk b = rk a + 1)
    (hμ : ∀ a b, cmp μ b a ≠ 0 → rk a + 2 ≤ rk b)
    (hk : ∀ a b, cmp k b a ≠ 0 → rk b + 1 = rk a)
    (hhtpy : ∀ z, δ (k z) + k (δ z) = z - j₁ (p₁ z)) (hpj : ∀ x, p₁ (j₁ x) = x)
    (hp : ∀ z : ∀ a, T a, (∀ a, rk a = 0 → z a = 0) → p₁ z = 0) :
    (∀ z, (δ + μ) (pertK k μ z) + pertK k μ ((δ + μ) z) = z - pertJ j₁ k μ (p₁ z)) ∧
    (∀ x, (δ + μ) (pertJ j₁ k μ x) = 0) ∧
    (∀ z, p₁ ((δ + μ) z) = 0) ∧
    (∀ x, p₁ (pertJ j₁ k μ x) = x) := by
  have r1 := kmu_raises hk hμ
  have r2 := muk_raises hk hμ
  have n1 : IsNilpotent (k * μ) := (str_rkIdx r1).isNilpotent
  have n2 : IsNilpotent (μ * k) := (str_rkIdx r2).isNilpotent
  have hX := X_mul_inv n1
  have hX1 := inv_mul_X n1
  have hX'1 := X'_mul_inv n2
  set Y := invX k μ with hY
  set Y' := invX' k μ with hY'
  set jp : Module.End 𝕜 (∀ a, T a) := j₁ ∘ₗ p₁ with hjp
  have hh : δ * k + k * δ = 1 - jp := LinearMap.ext fun z => hhtpy z
  -- `p₁` does not see `μ k` and `k μ`
  have pX' : ∀ z, p₁ (Y' z) = p₁ z := by
    intro z
    have h := congrArg (fun f : Module.End 𝕜 (∀ a, T a) => p₁ (f z)) hX'1
    simp only [add_mul, one_mul, LinearMap.add_apply, map_add, one_apply_eq_self] at h
    have h2 : p₁ ((μ * k * Y') z) = 0 := p_raise hp r2 (Y' z)
    rw [h2, add_zero] at h
    exact h
  have pX : ∀ z, p₁ (Y z) = p₁ z := by
    intro z
    have h := congrArg (fun f : Module.End 𝕜 (∀ a, T a) => p₁ (f z)) hX
    simp only [add_mul, one_mul, LinearMap.add_apply, map_add, one_apply_eq_self] at h
    have h2 : p₁ ((k * μ * Y) z) = 0 := p_raise hp r1 (Y z)
    rw [h2, add_zero] at h
    exact h
  have pD : ∀ z, p₁ ((δ + μ) z) = 0 := by
    intro z
    rw [LinearMap.add_apply, map_add, p_raise hp (fun a b h => by have := hδ a b h; omega),
      p_raise hp (fun a b h => by have := hμ a b h; omega), add_zero]
  -- `μ D + D μ = μ²`
  have hμD : μ * (δ + μ) + (δ + μ) * μ = μ * μ := by
    have h : μ * (δ + μ) + (δ + μ) * μ = (δ + μ) * (δ + μ) - δ * δ + μ * μ := by ncr
    rw [h, hD, hδ2]; simp
  have hK : pertK k μ = k * Y' := pertK_eq n1
  -- `𝖷 (D k₁ + k₁ D) 𝖷' = 𝖷 𝖷' - j₁ p₁`
  have key : (1 + k * μ) * ((δ + μ) * pertK k μ + pertK k μ * (δ + μ)) * (1 + μ * k)
      = (1 + k * μ) * (1 + μ * k) - jp := by
    have e1 : (1 + k * μ) * ((δ + μ) * pertK k μ) * (1 + μ * k) = (1 + k * μ) * (δ + μ) * k := by
      have h : Y' * (1 + μ * k) = 1 := inv_mul_X' n2
      calc _ = (1 + k * μ) * (δ + μ) * k * (Y' * (1 + μ * k)) := by rw [hK]; ncr
        _ = _ := by rw [h, mul_one]
    have e2 : (1 + k * μ) * (pertK k μ * (δ + μ)) * (1 + μ * k) = k * (δ + μ) * (1 + μ * k) := by
      calc _ = ((1 + k * μ) * Y) * k * (δ + μ) * (1 + μ * k) := by
            change (1 + k * μ) * ((Y * k) * (δ + μ)) * (1 + μ * k) = _; ncr
        _ = _ := by rw [hX, one_mul]
    calc _ = (1 + k * μ) * ((δ + μ) * pertK k μ) * (1 + μ * k)
          + (1 + k * μ) * (pertK k μ * (δ + μ)) * (1 + μ * k) := by ncr
      _ = (1 + k * μ) * (δ + μ) * k + k * (δ + μ) * (1 + μ * k) := by rw [e1, e2]
      _ = (δ * k + k * δ) + μ * k + k * μ + k * (μ * (δ + μ) + (δ + μ) * μ) * k := by ncr
      _ = (1 - jp) + μ * k + k * μ + k * (μ * μ) * k := by rw [hh, hμD]
      _ = _ := by ncr
  have main : (δ + μ) * pertK k μ + pertK k μ * (δ + μ) = 1 - Y * jp * Y' := by
    calc _ = (Y * (1 + k * μ)) * ((δ + μ) * pertK k μ + pertK k μ * (δ + μ))
            * ((1 + μ * k) * Y') := by rw [hX1, hX'1, one_mul, mul_one]
      _ = Y * ((1 + k * μ) * ((δ + μ) * pertK k μ + pertK k μ * (δ + μ)) * (1 + μ * k)) * Y' := by
          ncr
      _ = Y * ((1 + k * μ) * (1 + μ * k) - jp) * Y' := by rw [key]
      _ = (Y * (1 + k * μ)) * ((1 + μ * k) * Y') - Y * jp * Y' := by ncr
      _ = _ := by rw [hX1, hX'1, one_mul]
  have m1 : ∀ z, (δ + μ) (pertK k μ z) + pertK k μ ((δ + μ) z) = z - pertJ j₁ k μ (p₁ z) := by
    intro z
    have h := congrArg (fun f : Module.End 𝕜 (∀ a, T a) => f z) main
    simp only [LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self] at h
    simp only [LinearMap.add_apply]
    rw [h]
    congr 1
    change Y (j₁ (p₁ (Y' z))) = Y (j₁ (p₁ z))
    rw [pX']
  refine ⟨m1, fun x => ?_, pD, fun x => (pX _).trans (hpj x)⟩
  -- the first formula commutes with `D`, and `p₁` is onto
  have hDD : ∀ z, (δ + μ) ((δ + μ) z) = 0 := fun z =>
    congrArg (fun f : Module.End 𝕜 (∀ a, T a) => f z) hD
  have h1 := congrArg (δ + μ) (m1 (j₁ x))
  rw [map_add, hDD, zero_add, map_sub, hpj] at h1
  have h2 := m1 ((δ + μ) (j₁ x))
  rw [hDD, map_zero, add_zero, pD, map_zero, sub_zero] at h2
  rw [h2] at h1
  exact sub_eq_self.mp h1.symm

end Identities

/-! ### The bounds -/

section Bounds

variable {𝕜 : Type*} [NormedField 𝕜] {σ : Type*} [Fintype σ]
variable {T : σ → Type*} [∀ a, AddCommGroup (T a)] [∀ a, Module 𝕜 (T a)]

/-- the weighted `ℓ²` norm `|sᵗ z|_β`, formula (19.5): `|sᵗ z|_β² = Σ_a (w_a s_aᵗ (s_a/s₊)^β |z_a|)²`; the
index `a` stands for the pair `(I,i)`, and `w_a = s_I^{-p(I) + N + i - l}`. -/
noncomputable def nb (N : ∀ a, Seminorm 𝕜 (T a)) (w s : σ → ℝ) (sp : ℝ) (t : ℤ) (β : ℝ)
    (z : ∀ a, T a) : ℝ :=
  Real.sqrt (∑ a, (w a * s a ^ t * (s a / sp) ^ β * N a (z a)) ^ 2)

variable {N : ∀ a, Seminorm 𝕜 (T a)} {w s : σ → ℝ} {sp : ℝ}

theorem nb_nonneg (t : ℤ) (β : ℝ) (z : ∀ a, T a) : 0 ≤ nb N w s sp t β z := Real.sqrt_nonneg _

/-- `sᵗ (s/s₊)^β = s₊ᵗ (s/s₊)^{β+t}` -/
theorem nb_shift (hs : ∀ a, 0 < s a) (hsp : 0 < sp) (t : ℤ) (β : ℝ) (z : ∀ a, T a) :
    nb N w s sp t β z = sp ^ t * nb N w s sp 0 (β + t) z := by
  have h0 : 0 ≤ sp ^ t := by positivity
  unfold nb
  conv_rhs => rw [← Real.sqrt_sq h0, ← Real.sqrt_mul (by positivity), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hq : 0 < s a / sp := div_pos (hs a) hsp
  have h : s a ^ t * (s a / sp) ^ β = sp ^ t * (s a / sp) ^ (β + t) := by
    rw [Real.rpow_add hq, Real.rpow_intCast, div_zpow]
    field_simp
  rw [← mul_pow]
  congr 1
  calc w a * s a ^ t * (s a / sp) ^ β * N a (z a)
      = w a * (s a ^ t * (s a / sp) ^ β) * N a (z a) := by ring
    _ = _ := by rw [h, zpow_zero]; ring

/-- `|·|_{β'} ≤ |·|_β` for `β ≤ β'`, since `s ≤ s₊` -/
theorem nb_mono (hw : ∀ a, 0 ≤ w a) (hs : ∀ a, 0 < s a) (hsp : 0 < sp) (hle : ∀ a, s a ≤ sp)
    (t : ℤ) {β β' : ℝ} (h : β ≤ β') (z : ∀ a, T a) : nb N w s sp t β' z ≤ nb N w s sp t β z := by
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun a _ => ?_
  have hq : 0 < s a / sp := div_pos (hs a) hsp
  have h1 : (s a / sp) ^ β' ≤ (s a / sp) ^ β :=
    Real.rpow_le_rpow_of_exponent_ge hq ((div_le_one hsp).mpr (hle a)) h
  have := hw a; have := hs a; have := apply_nonneg (N a) (z a)
  gcongr

theorem nb_add (hw : ∀ a, 0 ≤ w a) (hs : ∀ a, 0 < s a) (hsp : 0 < sp) (t : ℤ) (β : ℝ)
    (z z' : ∀ a, T a) :
    nb N w s sp t β (z + z') ≤ nb N w s sp t β z + nb N w s sp t β z' := by
  set v : σ → ℝ := fun a => w a * s a ^ t * (s a / sp) ^ β with hv
  have hv0 : ∀ a, 0 ≤ v a := fun a => by
    have := hw a; have := hs a
    have hq : 0 < s a / sp := div_pos (hs a) hsp
    positivity
  have h := Real.Lp_add_le Finset.univ (fun a => v a * N a (z a)) (fun a => v a * N a (z' a))
    (p := 2) (by norm_num)
  have e : ∀ f : σ → ℝ, (∑ a, |f a| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (∑ a, (f a) ^ 2) := by
    intro f
    rw [Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [e, e, e] at h
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)) h
  have h1 : N a ((z + z') a) ≤ N a (z a) + N a (z' a) := map_add_le_add (N a) _ _
  have h2 := hv0 a
  have h3 := apply_nonneg (N a) ((z + z') a)
  calc (v a * N a ((z + z') a)) ^ 2 ≤ (v a * (N a (z a) + N a (z' a))) ^ 2 := by gcongr
    _ = _ := by ring

theorem nb_neg (t : ℤ) (β : ℝ) (z : ∀ a, T a) : nb N w s sp t β (-z) = nb N w s sp t β z := by
  unfold nb; simp

theorem nb_zero (t : ℤ) (β : ℝ) : nb N w s sp t β (0 : ∀ a, T a) = 0 := by unfold nb; simp

theorem nb_sum (hw : ∀ a, 0 ≤ w a) (hs : ∀ a, 0 < s a) (hsp : 0 < sp) (t : ℤ) (β : ℝ)
    {κ : Type*} (A : Finset κ) (f : κ → ∀ a, T a) :
    nb N w s sp t β (∑ i ∈ A, f i) ≤ ∑ i ∈ A, nb N w s sp t β (f i) :=
  Finset.le_sum_of_subadditive _ (nb_zero t β).le (nb_add hw hs hsp t β) A f

variable {H₁ : Type*} [NormedAddCommGroup H₁] [Module 𝕜 H₁]

/-- **the bound for `j₁`** in the proof of Lemma 19.3: `|s⁻¹ j₁ x|_β ≤ C s₊⁻¹ |x|_(s₊)` for `β ≥ β₀ > 0`.
`P a` says that the index `a` is a vertex together with a summand of the exponent `e ≥ 1`; `ν a` is the summand,
with the weight `w_a = s_a^{n+e}`, `m (ν a) = n + e`; `j₁ x` is the constant cochain `x` on the vertices, and
`q i x = |x_i|`, so `s₊^{m i} |x_i| ≤ |x|_(s₊) = ‖x‖`.  `hcount`: the number of cells of a given size. -/
theorem j1_bound (hs : ∀ a, 0 < s a) (hsp : 0 < sp) (hle : ∀ a, s a ≤ sp) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (P : σ → Prop) [DecidablePred P] (ν : σ → κ) (m : κ → ℤ) (n : ℕ)
    (hm : ∀ a, P a → (n : ℤ) + 1 ≤ m (ν a)) (hwP : ∀ a, P a → w a = s a ^ m (ν a))
    (q : κ → H₁ → ℝ) (hq : ∀ a, P a → ∀ x, sp ^ m (ν a) * q (ν a) x ≤ ‖x‖)
    {j₁ : H₁ →ₗ[𝕜] (∀ a, T a)} (hj0 : ∀ x a, ¬ P a → j₁ x a = 0)
    (hj1 : ∀ x a, P a → N a (j₁ x a) ≤ q (ν a) x) {M : ℝ}
    (hcount : ∀ i (j : ℕ), (#{a | P a ∧ ν a = i ∧ (1 / 2 : ℝ) ^ (j + 1) < s a / sp ∧
      s a / sp ≤ (1 / 2 : ℝ) ^ j} : ℝ) ≤ M * 4 ^ (n * j))
    {β₀ : ℝ} (hb0 : 0 < β₀) : ∀ β, β₀ ≤ β → ∀ x, nb N w s sp (-1) β (j₁ x)
      ≤ Real.sqrt (Fintype.card κ * M / (1 - (1 / 4 : ℝ) ^ β₀)) * sp⁻¹ * ‖x‖ := by
  intro β hβ x
  have hu0 : ∀ a, 0 < s a / sp := fun a => div_pos (hs a) hsp
  have hu1 : ∀ a, s a / sp ≤ 1 := fun a => (div_le_one hsp).mpr (hle a)
  choose J J1 J2 using fun a => exists_nat_pow_near_of_lt_one (hu0 a) (hu1 a)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  set θ : ℝ := (1 / 4 : ℝ) ^ β₀ with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hb0
  have hM : ∀ _ : κ, 0 ≤ M := fun i => by
    have := (Nat.cast_nonneg _).trans (hcount i 0); simpa using this
  set B : ℝ := (sp⁻¹ * ‖x‖) ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  -- one cell
  have term : ∀ a, P a → (w a * s a ^ (-1 : ℤ) * (s a / sp) ^ β * N a (j₁ x a)) ^ 2
      ≤ B * ((1 / 4 : ℝ) ^ (n * J a) * θ ^ J a) := by
    intro a ha
    set u := s a / sp with hu
    have h0 := hu0 a
    have h1 := hu1 a
    have hsa : s a = sp * u := by rw [hu]; field_simp
    have e1 : w a * s a ^ (-1 : ℤ) = sp⁻¹ * sp ^ m (ν a) * u ^ (m (ν a) - 1) := by
      rw [hwP a ha, ← zpow_add₀ (hs a).ne', hsa, mul_zpow, ← sub_eq_add_neg,
        zpow_sub_one₀ hsp.ne']
      ring
    have e2 : u ^ (m (ν a) - 1) * u ^ β ≤ ((1 / 2 : ℝ) ^ J a) ^ ((n : ℝ) + β₀) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add h0]
      have h2 : (n : ℝ) + β₀ ≤ ((m (ν a) - 1 : ℤ) : ℝ) + β := by
        have : ((n : ℤ) : ℝ) ≤ ((m (ν a) - 1 : ℤ) : ℝ) := by exact_mod_cast (by linarith [hm a ha])
        push_cast at this ⊢; linarith
      exact (Real.rpow_le_rpow_of_exponent_ge h0 h1 h2).trans
        (Real.rpow_le_rpow h0.le (J2 a) (by positivity))
    have e3 : w a * s a ^ (-1 : ℤ) * u ^ β * N a (j₁ x a)
        ≤ sp⁻¹ * ‖x‖ * ((1 / 2 : ℝ) ^ J a) ^ ((n : ℝ) + β₀) := by
      have hz : 0 < sp ^ m (ν a) := by positivity
      calc w a * s a ^ (-1 : ℤ) * u ^ β * N a (j₁ x a)
          = sp⁻¹ * (sp ^ m (ν a) * N a (j₁ x a)) * (u ^ (m (ν a) - 1) * u ^ β) := by rw [e1]; ring
        _ ≤ sp⁻¹ * ‖x‖ * (u ^ (m (ν a) - 1) * u ^ β) := by
            have : sp ^ m (ν a) * N a (j₁ x a) ≤ ‖x‖ :=
              (mul_le_mul_of_nonneg_left (hj1 x a ha) hz.le).trans (hq a ha x)
            gcongr
        _ ≤ _ := by gcongr
    have e4 : 0 ≤ w a * s a ^ (-1 : ℤ) * u ^ β * N a (j₁ x a) := by
      have := apply_nonneg (N a) (j₁ x a)
      rw [e1]; positivity
    refine (pow_le_pow_left₀ e4 e3 2).trans (le_of_eq ?_)
    have e5 : (((1 / 2 : ℝ) ^ J a) ^ ((n : ℝ) + β₀)) ^ 2 = (1 / 4 : ℝ) ^ (n * J a) * θ ^ J a := by
      have h4 : ((1 / 2 : ℝ) ^ J a) ^ 2 = (1 / 4 : ℝ) ^ J a := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h5 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J a := by positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul h5, mul_comm, Real.rpow_mul h5, Real.rpow_natCast, h4,
        Real.rpow_add (by positivity), Real.rpow_natCast, ← pow_mul, mul_comm (J a) n, hθ,
        ← Real.rpow_natCast ((1 / 4 : ℝ) ^ β₀) (J a), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (1 / 4 : ℝ) (J a), ← Real.rpow_mul (by norm_num), mul_comm β₀]
    rw [mul_pow, e5]
  -- the sum over the cells, by size
  obtain ⟨R, hR⟩ : ∃ R, ∀ a, J a < R := ⟨(Finset.univ.sup J) + 1, fun a =>
    Nat.lt_succ_of_le (Finset.le_sup (f := J) (Finset.mem_univ a))⟩
  have sum1 : ∑ a, (w a * s a ^ (-1 : ℤ) * (s a / sp) ^ β * N a (j₁ x a)) ^ 2
      ≤ ∑ a with P a, B * ((1 / 4 : ℝ) ^ (n * J a) * θ ^ J a) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs with ha
    · exact term a ha
    · rw [hj0 x a ha, map_zero]; simp
  have sum2 : ∑ a with P a, B * ((1 / 4 : ℝ) ^ (n * J a) * θ ^ J a)
      ≤ ∑ _i : κ, ∑ j ∈ Finset.range R, B * (M * θ ^ j) := by
    rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to
      (g := fun a => (ν a, J a)) (t := Finset.univ ×ˢ Finset.range R)
      (fun a _ => by simp [hR a])]
    refine Finset.sum_le_sum fun p _ => ?_
    obtain ⟨i, j⟩ := p
    have h1 : ∀ a ∈ ({a | P a} : Finset σ).filter (fun a => (ν a, J a) = (i, j)),
        B * ((1 / 4 : ℝ) ^ (n * J a) * θ ^ J a) = B * ((1 / 4 : ℝ) ^ (n * j) * θ ^ j) := by
      intro a ha
      have : J a = j := (Prod.mk.inj (Finset.mem_filter.mp ha).2).2
      rw [this]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    have h2 : ((({a | P a} : Finset σ).filter (fun a => (ν a, J a) = (i, j))).card : ℝ)
        ≤ M * 4 ^ (n * j) := by
      refine le_trans ?_ (hcount i j)
      norm_cast
      refine Finset.card_le_card fun a ha => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at ha ⊢
      obtain ⟨h3, h4, h5⟩ := ha
      subst h5
      exact ⟨h3, h4, J1 a, J2 a⟩
    calc _ ≤ M * 4 ^ (n * j) * (B * ((1 / 4 : ℝ) ^ (n * j) * θ ^ j)) := by gcongr
      _ = B * (M * θ ^ j) * ((4 : ℝ) ^ (n * j) * (1 / 4 : ℝ) ^ (n * j)) := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  have sum3 : ∑ _i : κ, ∑ j ∈ Finset.range R, B * (M * θ ^ j)
      ≤ Fintype.card κ * M / (1 - θ) * B := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨i⟩⟩
    · simp
    have h1 : ∑ j ∈ Finset.range R, θ ^ j ≤ (1 - θ)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hθ0.le hθ1]
      exact (summable_geometric_of_lt_one hθ0.le hθ1).sum_le_tsum _ (fun j _ => by positivity)
    have h2 := hM i
    calc (Fintype.card κ : ℝ) * ∑ j ∈ Finset.range R, B * (M * θ ^ j)
        = Fintype.card κ * (B * M) * ∑ j ∈ Finset.range R, θ ^ j := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ Fintype.card κ * (B * M) * (1 - θ)⁻¹ := by gcongr
      _ = _ := by rw [div_eq_mul_inv]; ring
  unfold nb
  refine (Real.sqrt_le_sqrt (sum1.trans (sum2.trans sum3))).trans (le_of_eq ?_)
  rw [Real.sqrt_mul' _ hB0, hB, Real.sqrt_sq (by positivity)]; ring

/-- **Lemma 19.3, the bounds (19.8)** for `k₁` and `j₁'`.  `Λ ≥ 1` stands for `L^{C♭}`, `η` for `C♭ ε`, `K`
bounds `p(I)`.  Assumed: (19.7) and the third bound in (19.6).  The bound `hj` for `j₁` is `j1_bound`.  All
exponents are in `[β₀, β₁]`, `0 < β₀`, `β₁ < 1`. -/
theorem lemma_19_3_bounds [DecidableEq σ] (hw : ∀ a, 0 ≤ w a) (hs : ∀ a, 0 < s a) (hsp : 0 < sp)
    (hle : ∀ a, s a ≤ sp) {rk : σ → ℕ} {K : ℕ} (hrk : ∀ a, rk a ≤ K)
    {μ k : Module.End 𝕜 (∀ a, T a)} {j₁ : H₁ →ₗ[𝕜] (∀ a, T a)}
    (hμ : ∀ a b, cmp μ b a ≠ 0 → rk a + 2 ≤ rk b) (hk : ∀ a b, cmp k b a ≠ 0 → rk b + 1 = rk a)
    {Λ η β₀ β₁ : ℝ} (hΛ : 1 ≤ Λ) (hη : 0 ≤ η) (hb0 : 0 < β₀) (hb1 : β₁ < 1)
    -- (19.7)
    (h197 : ∀ β β', 0 ≤ β → β ≤ β' → β' ≤ β₁ → β₀ ≤ β' → ∀ z,
      nb N w s sp (-1) β' (k z) ≤ Λ * nb N w s sp 0 β z)
    -- (19.6), third bound
    (h196 : ∀ β, -1 ≤ β → β ≤ 1 → ∀ z, nb N w s sp 1 (β + η) (μ z) ≤ Λ * nb N w s sp 0 β z)
    -- the bound for `j₁`
    (hj : ∀ β, β₀ ≤ β → β ≤ β₁ → ∀ x, nb N w s sp (-1) β (j₁ x) ≤ Λ * sp⁻¹ * ‖x‖) :
    (∀ β β', β₀ ≤ β → β + K * η ≤ β' → β' ≤ β₁ → ∀ z,
      nb N w s sp (-1) β' (pertK k μ z) ≤ ((K + 1) * Λ ^ (2 * K + 1)) * nb N w s sp 0 β z) ∧
    (∀ β, β₀ + K * η ≤ β → β ≤ β₁ → ∀ x,
      nb N w s sp (-1) β (pertJ j₁ k μ x) ≤ ((K + 1) * Λ ^ (2 * K + 1)) * sp⁻¹ * ‖x‖) := by
  have hΛ0 : 0 ≤ Λ := by linarith
  -- each factor `k μ` maps the norm `|s⁻¹ ·|_β` to `|s⁻¹ ·|_{β+η}`
  have one : ∀ β, β₀ ≤ β → β + η ≤ β₁ → ∀ y,
      nb N w s sp (-1) (β + η) (k (μ y)) ≤ Λ ^ 2 * nb N w s sp (-1) β y := by
    intro β hβ hβ1 y
    have h1 := h197 (β + η) (β + η) (by linarith) le_rfl hβ1 (by linarith) (μ y)
    have h2 := h196 (β - 1) (by linarith) (by linarith) y
    rw [nb_shift hs hsp 1] at h2
    have h3 : nb N w s sp 0 (β + η) (μ y) ≤ Λ * nb N w s sp (-1) β y := by
      rw [nb_shift hs hsp (-1)]
      have e : β - 1 + η + ((1 : ℤ) : ℝ) = β + η := by push_cast; ring
      have e' : β + ((-1 : ℤ) : ℝ) = β - 1 := by push_cast; ring
      rw [e, zpow_one] at h2
      rw [e', zpow_neg_one]
      calc nb N w s sp 0 (β + η) (μ y) = sp⁻¹ * (sp * nb N w s sp 0 (β + η) (μ y)) := by
            field_simp
        _ ≤ sp⁻¹ * (Λ * nb N w s sp 0 (β - 1) y) := by gcongr
        _ = _ := by ring
    calc _ ≤ Λ * nb N w s sp 0 (β + η) (μ y) := h1
      _ ≤ Λ * (Λ * nb N w s sp (-1) β y) := by gcongr
      _ = _ := by ring
  have pow : ∀ (i : ℕ) β, β₀ ≤ β → β + i * η ≤ β₁ → ∀ y,
      nb N w s sp (-1) (β + i * η) (((k * μ) ^ i) y) ≤ Λ ^ (2 * i) * nb N w s sp (-1) β y := by
    intro i
    induction i with
    | zero => intro β _ _ y; simp
    | succ i ih =>
      intro β hβ h1 y
      have h2 : β + i * η ≤ β₁ := by
        push_cast at h1; nlinarith
      have h3 : β₀ ≤ β + i * η := by
        have : 0 ≤ (i:ℝ) * η := by positivity
        linarith
      have h4 := one (β + i * η) h3 (by push_cast at h1; linarith) (((k * μ) ^ i) y)
      have h5 := ih β hβ h2 y
      have e : β + ((i + 1 : ℕ) : ℝ) * η = β + i * η + η := by push_cast; ring
      rw [e, pow_succ' (k * μ) i]
      change nb N w s sp (-1) (β + i * η + η) (k (μ (((k * μ) ^ i) y))) ≤ _
      calc _ ≤ Λ ^ 2 * nb N w s sp (-1) (β + i * η) (((k * μ) ^ i) y) := h4
        _ ≤ Λ ^ 2 * (Λ ^ (2 * i) * nb N w s sp (-1) β y) := by gcongr
        _ = _ := by ring
  -- the geometric series
  have hnil : (k * μ) ^ (K + 1) = 0 :=
    (str_rkIdx (kmu_raises hk hμ)).pow_eq_zero (fun a => Nat.lt_succ_of_le (hrk a))
  have ser : ∀ β β', β₀ ≤ β → β + K * η ≤ β' → β' ≤ β₁ → ∀ y,
      nb N w s sp (-1) β' (invX k μ y) ≤ (K + 1) * Λ ^ (2 * K) * nb N w s sp (-1) β y := by
    intro β β' hβ h1 h2 y
    rw [invX_eq_sum hnil, LinearMap.sum_apply]
    refine (nb_sum hw hs hsp _ _ _ _).trans ?_
    have h3 : ∀ i ∈ Finset.range (K + 1), nb N w s sp (-1) β' (((-(k * μ)) ^ i) y)
        ≤ Λ ^ (2 * K) * nb N w s sp (-1) β y := by
      intro i hi
      have hi' : i ≤ K := by have := Finset.mem_range.mp hi; omega
      have hiK : (i : ℝ) * η ≤ K * η := by gcongr
      have e : nb N w s sp (-1) β' (((-(k * μ)) ^ i) y)
          = nb N w s sp (-1) β' (((k * μ) ^ i) y) := by
        rcases Nat.even_or_odd i with h | h
        · have e0 : (-(k * μ)) ^ i = (k * μ) ^ i := h.neg_pow (k * μ)
          rw [e0]
        · have e0 : (-(k * μ)) ^ i = -(k * μ) ^ i := h.neg_pow (k * μ)
          rw [e0, LinearMap.neg_apply, nb_neg]
      rw [e]
      calc _ ≤ nb N w s sp (-1) (β + i * η) (((k * μ) ^ i) y) :=
            nb_mono hw hs hsp hle _ (by linarith) _
        _ ≤ Λ ^ (2 * i) * nb N w s sp (-1) β y := pow i β hβ (by linarith) y
        _ ≤ _ := by
            have := nb_nonneg (N := N) (w := w) (s := s) (sp := sp) (-1) β y
            gcongr
    refine (Finset.sum_le_sum h3).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  constructor
  · intro β β' hβ h1 h2 z
    have hKη : 0 ≤ K * η := by positivity
    have h3 := h197 β β (by linarith) le_rfl (by linarith) hβ z
    change nb N w s sp (-1) β' (invX k μ (k z)) ≤ _
    calc _ ≤ (K + 1) * Λ ^ (2 * K) * nb N w s sp (-1) β (k z) := ser β β' hβ h1 h2 _
      _ ≤ (K + 1) * Λ ^ (2 * K) * (Λ * nb N w s sp 0 β z) := by gcongr
      _ = _ := by ring
  · intro β h1 h2 x
    have h3 := hj (β - K * η) (by linarith) (by have : 0 ≤ K * η := by positivity
                                                linarith) x
    change nb N w s sp (-1) β (invX k μ (j₁ x)) ≤ _
    calc _ ≤ (K + 1) * Λ ^ (2 * K) * nb N w s sp (-1) (β - K * η) (j₁ x) :=
          ser _ β (by linarith) (by linarith) h2 _
      _ ≤ (K + 1) * Λ ^ (2 * K) * (Λ * sp⁻¹ * ‖x‖) := by gcongr
      _ = _ := by ring

end Bounds

end LeanCore
