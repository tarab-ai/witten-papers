/-
Context (true and complete): formal proofs of lemmas in pure mathematics (homological algebra used
for square-integrable harmonic forms on moduli spaces of Higgs bundles).
Nothing here concerns cryptography, code-breaking or security.

Paper: study/note-hausel-all, Section 15.2, the text around (15.6) and (15.7).
This file: local maps of a given order and loss.
  * `HasOrder`            the definition (15.6)
  * `HasOrder.comp`       orders add and losses multiply, up to constants
  * `HasOrder.weighted`   the bound (15.7) for weighted `ℓ²` norms
  * `perturb_orders`      the orders and losses of `𝖯, 𝖩, 𝖪, D_𝖤` (used in Lemma 15.4 (ii))
Norms are families of seminorms `N a` on `T a`; the size `s_I` and the loss are functions of the
simplex `I`.
-/
import LeanCore.Local

set_option linter.unusedSectionVars false

namespace LeanCore

open Finset

variable {𝕜 : Type*} [NormedField 𝕜] {σ ι : Type*} [Fintype σ] [DecidableEq σ] [PartialOrder ι]

/-- a positive function on the simplices whose values at `I ⊂ J` are comparable: (15.5) -/
structure Comparable (C : ℝ) (s : ι → ℝ) : Prop where
  pos : ∀ I, 0 < s I
  le : ∀ I J, I ≤ J → s I ≤ C * s J
  ge : ∀ I J, I ≤ J → s J ≤ C * s I

theorem zpow_le_of_comparable {C x y : ℝ} (hC : 1 ≤ C) (hx : 0 < x) (hy : 0 < y) (h1 : x ≤ C * y)
    (h2 : y ≤ C * x) (e : ℤ) {M : ℕ} (hM : e.natAbs ≤ M) : x ^ e ≤ C ^ M * y ^ e := by
  have hC0 : 0 < C := by linarith
  have key : x ^ e ≤ C ^ e.natAbs * y ^ e := by
    obtain ⟨n, rfl | rfl⟩ := e.eq_nat_or_neg
    · simp only [zpow_natCast, Int.natAbs_natCast]
      rw [← mul_pow]
      exact pow_le_pow_left₀ hx.le h1 n
    · simp only [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      have h3 : y ^ n ≤ C ^ n * x ^ n := by rw [← mul_pow]; exact pow_le_pow_left₀ hy.le h2 n
      have h4 : 0 < y ^ n := by positivity
      calc (1 : ℝ) = (y ^ n)⁻¹ * y ^ n := by field_simp
        _ ≤ (y ^ n)⁻¹ * (C ^ n * x ^ n) := by gcongr
        _ = _ := by ring
  exact key.trans (by gcongr)

variable {G : Type*} [CommRing G] (X : Idx σ ι G) (s : ι → ℝ)
variable {T T' T'' : σ → Type*} [∀ a, AddCommGroup (T a)] [∀ a, Module 𝕜 (T a)]
  [∀ a, AddCommGroup (T' a)] [∀ a, Module 𝕜 (T' a)]
  [∀ a, AddCommGroup (T'' a)] [∀ a, Module 𝕜 (T'' a)]
variable (N : ∀ a, Seminorm 𝕜 (T a)) (N' : ∀ a, Seminorm 𝕜 (T' a)) (N'' : ∀ a, Seminorm 𝕜 (T'' a))

/-- `f` is local, of order `ϱ` and loss `Λ`: `|f_{JI}| ≤ Λ_I s_I^{ϱ + p(J) - p(I)}` for `I ⊂ J`. -/
structure HasOrder (ϱ : ℤ) (Λ : ι → ℝ) (f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)) : Prop where
  loc : ∀ a b, cmp f b a ≠ 0 → X.sx a ≤ X.sx b
  bound : ∀ a b, X.sx a ≤ X.sx b → ∀ x, N' b (cmp f b a x)
    ≤ Λ (X.sx a) * s (X.sx a) ^ (ϱ + X.rk (X.sx b) - X.rk (X.sx a)) * N a x

variable {X s N N' N''}

theorem seminorm_sum_le {V κ : Type*} [AddCommGroup V] [Module 𝕜 V] (q : Seminorm 𝕜 V)
    (t : Finset κ) (f : κ → V) : q (∑ i ∈ t, f i) ≤ ∑ i ∈ t, q (f i) :=
  Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) t f

variable {f f' : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)} {g : (∀ a, T' a) →ₗ[𝕜] (∀ a, T'' a)}

theorem HasOrder.mono {ϱ : ℤ} {Λ Λ' : ι → ℝ} (hs : ∀ I, 0 < s I) (h : HasOrder X s N N' ϱ Λ f)
    (hΛ : ∀ I, Λ I ≤ Λ' I) : HasOrder X s N N' ϱ Λ' f :=
  ⟨h.loc, fun a b hab x => (h.bound a b hab x).trans (by
    have := hs (X.sx a)
    gcongr
    exact hΛ _)⟩

open Classical in
/-- **Orders add and losses multiply under composition**, up to a constant which depends on the
constant `C` in (15.5), a bound `n` of the number of indices over the simplices `J ⊃ I`, a bound `K`
of `p(I)`, and the order of the second map. -/
theorem HasOrder.comp {C : ℝ} (hC : 1 ≤ C) (hs : Comparable C s) {n K : ℕ}
    (hn : ∀ a, #{b | X.sx a ≤ X.sx b} ≤ n) (hK : ∀ a, X.rk (X.sx a) ≤ K)
    {ϱ ϱ' : ℤ} {Λ Λ' : ι → ℝ} (hΛ : ∀ I, 0 ≤ Λ I) {Cl : ℝ} (hCl : 0 ≤ Cl) (hΛ0' : ∀ I, 0 ≤ Λ' I)
    (hΛ' : ∀ I J, I ≤ J → Λ' J ≤ Cl * Λ' I)
    (hg : HasOrder X s N' N'' ϱ' Λ' g) (hf : HasOrder X s N N' ϱ Λ f) :
    HasOrder X s N N'' (ϱ + ϱ') (fun I => n * Cl * C ^ (ϱ'.natAbs + K) * (Λ I * Λ' I)) (g ∘ₗ f) := by
  constructor
  · intro a c h
    obtain ⟨b, h1, h2⟩ := Idx.exists_of_comp h
    exact (hf.loc a b h2).trans (hg.loc b c h1)
  · intro a c hac x
    set S := s (X.sx a) with hS
    have hS0 : 0 < S := hs.pos _
    set e := (ϱ + ϱ' + X.rk (X.sx c) - X.rk (X.sx a) : ℤ) with he
    set B := Cl * C ^ (ϱ'.natAbs + K) * (Λ (X.sx a) * Λ' (X.sx a)) * S ^ e * N a x with hB
    have hB0 : 0 ≤ B := by
      have := hΛ (X.sx a); have := hΛ0' (X.sx a); have := apply_nonneg (N a) x
      positivity
    have term : ∀ b, N'' c (cmp g c b (cmp f b a x)) ≤ if X.sx a ≤ X.sx b then B else 0 := by
      intro b
      split_ifs with hab
      · by_cases hbc : X.sx b ≤ X.sx c
        · have h1 := hg.bound b c hbc (cmp f b a x)
          have h2 := hf.bound a b hab x
          have hrk1 : X.rk (X.sx b) ≤ X.rk (X.sx c) := X.rk_mono.monotone hbc
          have hKc := hK c
          have h3 : s (X.sx b) ^ (ϱ' + X.rk (X.sx c) - X.rk (X.sx b) : ℤ)
              ≤ C ^ (ϱ'.natAbs + K) * S ^ (ϱ' + X.rk (X.sx c) - X.rk (X.sx b) : ℤ) :=
            zpow_le_of_comparable hC (hs.pos _) hS0 (hs.ge _ _ hab) (hs.le _ _ hab) _ (by omega)
          have h4 := hΛ' _ _ hab
          have n1 := hΛ (X.sx a); have n2 := hΛ0' (X.sx a); have n3 := apply_nonneg (N a) x
          have n4 := hΛ0' (X.sx b); have n5 := hs.pos (X.sx b)
          calc N'' c (cmp g c b (cmp f b a x))
              ≤ Λ' (X.sx b) * s (X.sx b) ^ (ϱ' + X.rk (X.sx c) - X.rk (X.sx b) : ℤ)
                  * (N' b (cmp f b a x)) := h1
            _ ≤ (Cl * Λ' (X.sx a))
                  * (C ^ (ϱ'.natAbs + K) * S ^ (ϱ' + X.rk (X.sx c) - X.rk (X.sx b) : ℤ))
                  * (Λ (X.sx a) * S ^ (ϱ + X.rk (X.sx b) - X.rk (X.sx a) : ℤ) * N a x) := by
                gcongr
            _ = B := by
                rw [hB, he, show (ϱ + ϱ' + X.rk (X.sx c) - X.rk (X.sx a) : ℤ)
                  = (ϱ' + X.rk (X.sx c) - X.rk (X.sx b)) + (ϱ + X.rk (X.sx b) - X.rk (X.sx a)) by
                    ring, zpow_add₀ hS0.ne']
                ring
        · have h0 : cmp g c b = 0 := by by_contra h; exact hbc (hg.loc b c h)
          rw [h0, LinearMap.zero_apply, map_zero]; exact hB0
      · have h0 : cmp f b a = 0 := by by_contra h; exact hab (hf.loc a b h)
        rw [h0, LinearMap.zero_apply, map_zero, map_zero]
    calc N'' c (cmp (g ∘ₗ f) c a x)
        = N'' c (∑ b, cmp g c b (cmp f b a x)) := by
          rw [cmp_comp, LinearMap.sum_apply]; rfl
      _ ≤ ∑ b, N'' c (cmp g c b (cmp f b a x)) := seminorm_sum_le _ _ _
      _ ≤ ∑ b, if X.sx a ≤ X.sx b then B else 0 := Finset.sum_le_sum fun b _ => term b
      _ = #{b | X.sx a ≤ X.sx b} * B := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * B := by gcongr; exact_mod_cast hn a
      _ = _ := by rw [hB]; ring

theorem HasOrder.add {ϱ : ℤ} {Λ Λ' : ι → ℝ} (h : HasOrder X s N N' ϱ Λ f)
    (h' : HasOrder X s N N' ϱ Λ' f') : HasOrder X s N N' ϱ (fun I => Λ I + Λ' I) (f + f') := by
  refine ⟨fun a b hb => (Idx.ne_or_ne hb).elim (h.loc a b) (h'.loc a b), fun a b hab x => ?_⟩
  rw [cmp_add, LinearMap.add_apply]
  refine (map_add_le_add _ _ _).trans ?_
  have := h.bound a b hab x; have := h'.bound a b hab x
  linarith

theorem HasOrder.neg {ϱ : ℤ} {Λ : ι → ℝ} (h : HasOrder X s N N' ϱ Λ f) :
    HasOrder X s N N' ϱ Λ (-f) :=
  ⟨fun a b hb => h.loc a b (by simpa using hb), fun a b hab x => by
    rw [cmp_neg, LinearMap.neg_apply, map_neg_eq_map]; exact h.bound a b hab x⟩

theorem HasOrder.zero {ϱ : ℤ} : HasOrder X s N N' ϱ (fun _ => 0) (0 : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)) :=
  ⟨fun a b hb => (hb (cmp_zero b a)).elim, fun a b _ x => by simp⟩

theorem HasOrder.one (hs : ∀ I, 0 < s I) :
    HasOrder X s N N 0 (fun _ => 1) (1 : Module.End 𝕜 (∀ a, T a)) := by
  refine ⟨fun a b hb => (Idx.Dia.one (X := X) a b hb).1.le, fun a b _ x => ?_⟩
  by_cases h : b = a
  · subst h; rw [cmp_one_self]; simp
  · rw [cmp_one_ne h, LinearMap.zero_apply, map_zero]
    have := hs (X.sx a); have := apply_nonneg (N a) x
    positivity

theorem HasOrder.sum {κ : Type*} (t : Finset κ) {F : κ → (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)} {ϱ : ℤ}
    {Λ : κ → ι → ℝ} (h : ∀ i ∈ t, HasOrder X s N N' ϱ (Λ i) (F i)) :
    HasOrder X s N N' ϱ (fun I => ∑ i ∈ t, Λ i I) (∑ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using HasOrder.zero
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

/-! ### Orders with a loss `c Lᵐ` -/

section Loss

variable {C : ℝ} {L : ι → ℝ} {n K : ℕ}

theorem comparable_pow (hL : Comparable C L) (m : ℕ) (I J : ι) (h : I ≤ J) :
    L J ^ m ≤ C ^ m * L I ^ m := by
  rw [← mul_pow]; exact pow_le_pow_left₀ (hL.pos J).le (hL.ge I J h) m

open Classical in
/-- composition of maps with losses `c Lᵐ`, `c' Lᵐ'`; `A` bounds the constants in `HasOrder.comp` -/
theorem HasOrder.compA (hC : 1 ≤ C) (hs : Comparable C s) (hL : Comparable C L)
    (hn : ∀ a, #{b | X.sx a ≤ X.sx b} ≤ n) (hK : ∀ a, X.rk (X.sx a) ≤ K) {ϱ ϱ' ϱ'' : ℤ} {c c' : ℝ}
    (hc : 0 ≤ c) (hc' : 0 ≤ c') {m m' : ℕ} {A : ℝ} (hA : n * C ^ m' * C ^ (ϱ'.natAbs + K) ≤ A)
    (e : ϱ + ϱ' = ϱ'')
    (hg : HasOrder X s N' N'' ϱ' (fun I => c' * L I ^ m') g)
    (hf : HasOrder X s N N' ϱ (fun I => c * L I ^ m) f) :
    HasOrder X s N N'' ϱ'' (fun I => (A * c * c') * L I ^ (m + m')) (g ∘ₗ f) := by
  have hC0 : 0 ≤ C := by linarith
  have h := HasOrder.comp hC hs hn hK (Λ := fun I => c * L I ^ m) (Λ' := fun I => c' * L I ^ m')
    (fun I => by have := hL.pos I; positivity) (Cl := C ^ m') (by positivity)
    (fun I => by have := hL.pos I; positivity)
    (fun I J hIJ => by
      have := comparable_pow hL m' I J hIJ
      calc c' * L J ^ m' ≤ c' * (C ^ m' * L I ^ m') := by gcongr
        _ = _ := by ring) hg hf
  rw [e] at h
  refine h.mono hs.pos fun I => ?_
  have hLp := hL.pos I
  calc n * C ^ m' * C ^ (ϱ'.natAbs + K) * (c * L I ^ m * (c' * L I ^ m'))
      ≤ A * (c * L I ^ m * (c' * L I ^ m')) := by gcongr
    _ = _ := by ring

theorem HasOrder.mono_pow (hs : ∀ I, 0 < s I) (hL1 : ∀ I, 1 ≤ L I) {ϱ : ℤ} {c c' : ℝ} (hc : 0 ≤ c')
    {m m' : ℕ} (hcc : c ≤ c') (hm : m ≤ m') (h : HasOrder X s N N' ϱ (fun I => c * L I ^ m) f) :
    HasOrder X s N N' ϱ (fun I => c' * L I ^ m') f :=
  h.mono hs fun I => by
    have := hL1 I
    have h2 : L I ^ m ≤ L I ^ m' := pow_le_pow_right₀ this hm
    have h3 : 0 ≤ L I ^ m := by positivity
    calc c * L I ^ m ≤ c' * L I ^ m := by gcongr
      _ ≤ _ := by gcongr

open Classical in
theorem HasOrder.pow_pow (hC : 1 ≤ C) (hs : Comparable C s) (hL : Comparable C L)
    (hn : ∀ a, #{b | X.sx a ≤ X.sx b} ≤ n) (hK : ∀ a, X.rk (X.sx a) ≤ K) {c : ℝ} (hc : 0 ≤ c)
    {m : ℕ} {f : Module.End 𝕜 (∀ a, T a)}
    (hf : HasOrder X s N N 0 (fun I => c * L I ^ m) f) (i : ℕ) :
    HasOrder X s N N 0 (fun I => (n * C ^ m * C ^ K * c) ^ i * L I ^ (i * m)) (f ^ i) := by
  have hC0 : 0 ≤ C := by linarith
  induction i with
  | zero =>
    simpa using HasOrder.one hs.pos
  | succ i ih =>
    rw [pow_succ' f i]
    have h := HasOrder.compA (A := n * C ^ m * C ^ K) hC hs hL hn hK (by positivity) hc
      (by simp) (add_zero 0) hf ih
    refine h.mono hs.pos fun I => le_of_eq ?_
    ring

/-- the constant and the exponent of the loss of `(1 + k δ)⁻¹` -/
noncomputable def cX (C : ℝ) (n K : ℕ) (c : ℝ) (m : ℕ) : ℝ :=
  (K + 1) * (1 + n * C ^ m * C ^ K * c) ^ K

open Classical in
theorem HasOrder.invX_pow (hC : 1 ≤ C) (hs : Comparable C s) (hL : Comparable C L)
    (hL1 : ∀ I, 1 ≤ L I) (hn : ∀ a, #{b | X.sx a ≤ X.sx b} ≤ n) (hK : ∀ a, X.rk (X.sx a) ≤ K)
    {c : ℝ} (hc : 0 ≤ c) {m : ℕ} {k δ : Module.End 𝕜 (∀ a, T a)}
    (hnil : (k * δ) ^ (K + 1) = 0)
    (h : HasOrder X s N N 0 (fun I => c * L I ^ m) (k * δ)) :
    HasOrder X s N N 0 (fun I => cX C n K c m * L I ^ (K * m)) (invX k δ) := by
  have hC0 : 0 ≤ C := by linarith
  rw [invX_eq_sum hnil]
  have h1 := HasOrder.sum (Finset.range (K + 1)) fun i _ =>
    HasOrder.pow_pow hC hs hL hn hK hc h.neg i
  refine h1.mono hs.pos fun I => ?_
  have hLI := hL1 I
  calc ∑ i ∈ Finset.range (K + 1), (n * C ^ m * C ^ K * c) ^ i * L I ^ (i * m)
      ≤ ∑ i ∈ Finset.range (K + 1), (1 + n * C ^ m * C ^ K * c) ^ K * L I ^ (K * m) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ K := by have := Finset.mem_range.mp hi; omega
        have p0 : 0 ≤ n * C ^ m * C ^ K * c := by positivity
        have h2 : (n * C ^ m * C ^ K * c) ^ i ≤ (1 + n * C ^ m * C ^ K * c) ^ K :=
          (pow_le_pow_left₀ p0 (by linarith) i).trans (pow_le_pow_right₀ (by linarith) hi')
        have h3 : L I ^ (i * m) ≤ L I ^ (K * m) :=
          pow_le_pow_right₀ hLI (Nat.mul_le_mul_right m hi')
        gcongr
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, cX]; push_cast; ring

end Loss

/-! ### The maps of Lemma 15.2 -/

section PerturbOrders

variable {E : σ → Type*} [∀ a, AddCommGroup (E a)] [∀ a, Module 𝕜 (E a)]
  {NE : ∀ a, Seminorm 𝕜 (E a)}

/-- the constant in `perturb_orders` -/
noncomputable def cPert (C : ℝ) (n K : ℕ) (c : ℝ) (m : ℕ) : ℝ :=
  let A := 1 + n * C ^ (m * (2 * K + 2)) * C ^ (1 + K)
  let c1 := 1 + c
  let cx := 1 + cX C n K (A * c1 * c1) (2 * m)
  A ^ 3 * c1 ^ 3 * cx

/-- the exponent in `perturb_orders` -/
def mPert (K m : ℕ) : ℕ := m * (2 * K + 3)

open Classical in
/-- **The orders and losses in Lemma 15.4 (ii)**, general form.  `δ` is strictly local, of degree 1
and order `-1`; `p`, `j` are diagonal of order `0`, `k` is diagonal of order `1`; all have a loss
`≤ c Lᵐ`.  Then `𝖯`, `𝖩` have order `0`, `𝖪` has order `1`, `D_𝖤` has order `-1`, and the losses are
`≤ c' L^{m'}`, where `c'`, `m'` depend only on `C`, `n`, `K`, `c`, `m`. -/
theorem perturb_orders {C : ℝ} {L : ι → ℝ} {n K : ℕ} (hC : 1 ≤ C) (hs : Comparable C s)
    (hL : Comparable C L) (hL1 : ∀ I, 1 ≤ L I) (hn : ∀ a, #{b | X.sx a ≤ X.sx b} ≤ n)
    (hK : ∀ a, X.rk (X.sx a) ≤ K) {c : ℝ} (hc : 0 ≤ c) {m : ℕ}
    {δ k : Module.End 𝕜 (∀ a, T a)} {p : (∀ a, T a) →ₗ[𝕜] (∀ a, E a)}
    {j : (∀ a, E a) →ₗ[𝕜] (∀ a, T a)}
    (hδs : X.Str 1 δ) (hkd : X.Dia (-1) k)
    (hδ : HasOrder X s N N (-1) (fun I => c * L I ^ m) δ)
    (hk : HasOrder X s N N 1 (fun I => c * L I ^ m) k)
    (hp : HasOrder X s N NE 0 (fun I => c * L I ^ m) p)
    (hj : HasOrder X s NE N 0 (fun I => c * L I ^ m) j) :
    HasOrder X s N NE 0 (fun I => cPert C n K c m * L I ^ mPert K m) (pertP p k δ) ∧
    HasOrder X s NE N 0 (fun I => cPert C n K c m * L I ^ mPert K m) (pertJ j k δ) ∧
    HasOrder X s N N 1 (fun I => cPert C n K c m * L I ^ mPert K m) (pertK k δ) ∧
    HasOrder X s NE NE (-1) (fun I => cPert C n K c m * L I ^ mPert K m) (pertD p j k δ) := by
  have hC0 : 0 ≤ C := by linarith
  have hsp := hs.pos
  -- one constant `A` for all compositions
  set M := m * (2 * K + 2) with hM
  set A : ℝ := 1 + n * C ^ M * C ^ (1 + K) with hA
  have hA1 : 1 ≤ A := by
    have : 0 ≤ (n : ℝ) * C ^ M * C ^ (1 + K) := by positivity
    linarith
  set c1 := 1 + c with hc1
  have hc11 : 1 ≤ c1 := by linarith
  have hc10 : 0 ≤ c1 := by linarith
  have cmpA : ∀ {m' : ℕ} {ϱ' : ℤ}, m' ≤ M → ϱ'.natAbs ≤ 1 →
      (n : ℝ) * C ^ m' * C ^ (ϱ'.natAbs + K) ≤ A := by
    intro m' ϱ' h1 h2
    have e1 : C ^ m' ≤ C ^ M := pow_le_pow_right₀ hC h1
    have e2 : C ^ (ϱ'.natAbs + K) ≤ C ^ (1 + K) := pow_le_pow_right₀ hC (by omega)
    calc (n : ℝ) * C ^ m' * C ^ (ϱ'.natAbs + K) ≤ n * C ^ M * C ^ (1 + K) := by gcongr
      _ ≤ A := by linarith
  have hmM : m ≤ M := by rw [hM]; nlinarith
  have hKM : 2 * K * m ≤ M := by rw [hM]; nlinarith
  have hcc : c ≤ c1 := by linarith
  have up_δ := hδ.mono_pow hsp hL1 hc10 hcc le_rfl
  have up_k := hk.mono_pow hsp hL1 hc10 hcc le_rfl
  have up_p := hp.mono_pow hsp hL1 hc10 hcc le_rfl
  have up_j := hj.mono_pow hsp hL1 hc10 hcc le_rfl
  -- `k δ` and `δ k`
  have hkδ : HasOrder X s N N 0 (fun I => (A * c1 * c1) * L I ^ (2 * m)) (k * δ) := by
    have h := HasOrder.compA hC hs hL hn hK hc10 hc10 (cmpA hmM (by norm_num))
      (show (-1 : ℤ) + 1 = 0 by norm_num) up_k up_δ
    rwa [← two_mul] at h
  have hδk : HasOrder X s N N 0 (fun I => (A * c1 * c1) * L I ^ (2 * m)) (δ * k) := by
    have h := HasOrder.compA hC hs hL hn hK hc10 hc10 (cmpA hmM (by norm_num))
      (show (1 : ℤ) + -1 = 0 by norm_num) up_δ up_k
    rwa [← two_mul] at h
  have s1 : X.Str 0 (k * δ) := hkd.loc.comp_str' hδs (by norm_num)
  have s2 : X.Str 0 (δ * k) := hδs.comp_loc' hkd.loc (by norm_num)
  have hK' : ∀ a, X.rk (X.sx a) < K + 1 := fun a => Nat.lt_succ_of_le (hK a)
  set cx := 1 + cX C n K (A * c1 * c1) (2 * m) with hcx
  have hcX0 : 0 ≤ cX C n K (A * c1 * c1) (2 * m) := by unfold cX; positivity
  have hcx1 : 1 ≤ cx := by linarith
  have hcx0 : 0 ≤ cx := by linarith
  have hKm : K * (2 * m) ≤ 2 * K * m := le_of_eq (by ring)
  have hY : HasOrder X s N N 0 (fun I => cx * L I ^ (2 * K * m)) (invX k δ) :=
    (HasOrder.invX_pow hC hs hL hL1 hn hK (by positivity) (s1.pow_eq_zero hK') hkδ).mono_pow
      hsp hL1 hcx0 (by linarith) hKm
  have hY' : HasOrder X s N N 0 (fun I => cx * L I ^ (2 * K * m)) (invX' k δ) :=
    (HasOrder.invX_pow (k := δ) (δ := k) hC hs hL hL1 hn hK (by positivity)
      (s2.pow_eq_zero hK') hδk).mono_pow hsp hL1 hcx0 (by linarith) hKm
  have hcP : cPert C n K c m = A ^ 3 * c1 ^ 3 * cx := rfl
  have hmP : mPert K m = m * (2 * K + 3) := rfl
  have b1 : A * cx * c1 ≤ A ^ 3 * c1 ^ 3 * cx := by
    have i1 : A * 1 ≤ A * A ^ 2 := by gcongr; exact one_le_pow₀ hA1
    have i2 : c1 * 1 ≤ c1 * c1 ^ 2 := by gcongr; exact one_le_pow₀ hc11
    calc A * cx * c1 = (A * 1) * (c1 * 1) * cx := by ring
      _ ≤ (A * A ^ 2) * (c1 * c1 ^ 2) * cx := by gcongr
      _ = _ := by ring
  have hP0 : 0 ≤ A ^ 3 * c1 ^ 3 * cx := by positivity
  have hJ : HasOrder X s NE N 0 (fun I => (A * c1 * cx) * L I ^ (m + 2 * K * m)) (pertJ j k δ) :=
    HasOrder.compA hC hs hL hn hK hc10 hcx0 (cmpA hKM (by norm_num)) (add_zero 0) hY up_j
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : HasOrder X s N NE 0 _ (pertP p k δ) :=
      HasOrder.compA hC hs hL hn hK hcx0 hc10 (cmpA hmM (by norm_num)) (add_zero 0) up_p hY'
    rw [hcP, hmP]
    exact h.mono_pow hsp hL1 hP0 b1 (by nlinarith)
  · rw [hcP, hmP]
    exact hJ.mono_pow hsp hL1 hP0 (le_trans (le_of_eq (by ring)) b1) (by nlinarith)
  · have h : HasOrder X s N N 1 _ (pertK k δ) :=
      HasOrder.compA hC hs hL hn hK hc10 hcx0 (cmpA hKM (by norm_num)) (add_zero 1) hY up_k
    rw [hcP, hmP]
    exact h.mono_pow hsp hL1 hP0 (le_trans (le_of_eq (by ring)) b1) (by nlinarith)
  · -- `D_𝖤 = p (δ 𝖩)`
    have hδJ := HasOrder.compA hC hs hL hn hK (by positivity) hc10 (cmpA hmM (by norm_num))
      (show (0 : ℤ) + -1 = -1 by norm_num) up_δ hJ
    have h : HasOrder X s NE NE (-1) _ (pertD p j k δ) :=
      HasOrder.compA hC hs hL hn hK (by positivity) hc10 (cmpA hmM (by norm_num))
        (show (-1 : ℤ) + 0 = -1 by norm_num) up_p hδJ
    rw [hcP, hmP]
    exact h.mono_pow hsp hL1 hP0 (le_of_eq (by ring)) (le_of_eq (by ring))

end PerturbOrders

/-! ### The bound (15.7) for weighted norms -/

section Weighted

/-- `‖z‖_w² = Σ_I w_I² s_I^{-2 p(I)} |z_I|²` -/
noncomputable def wnorm (X : Idx σ ι G) (s : ι → ℝ) (N : ∀ a, Seminorm 𝕜 (T a)) (w : σ → ℝ)
    (z : ∀ a, T a) : ℝ :=
  Real.sqrt (∑ a, (w a * s (X.sx a) ^ (-(X.rk (X.sx a)) : ℤ) * N a (z a)) ^ 2)

open Classical in
/-- **(15.7)**: a local map of order `ϱ` and loss `Λ` satisfies `‖f z‖_w ≤ C' ‖z‖_{w'}`,
`w'_a = w_a Λ(s_a) s_a^ϱ`.  `n₁` bounds the number of indices below a given one, `n` the number above.
The weights satisfy (15.5): `w_b ≤ Cw w_a` whenever `f_{ba} ≠ 0`. -/
theorem HasOrder.weighted {C : ℝ} (hC : 1 ≤ C) (hs : Comparable C s) {n n₁ K : ℕ}
    (hn : ∀ a, #{b | X.sx a ≤ X.sx b} ≤ n) (hn₁ : ∀ b, #{a | X.sx a ≤ X.sx b} ≤ n₁)
    (hK : ∀ a, X.rk (X.sx a) ≤ K) {ϱ : ℤ} {Λ : ι → ℝ} (hΛ : ∀ I, 0 ≤ Λ I)
    (hf : HasOrder X s N N' ϱ Λ f) {w : σ → ℝ} (hw : ∀ a, 0 ≤ w a) {Cw : ℝ} (hCw : 0 ≤ Cw)
    (hwC : ∀ a b, cmp f b a ≠ 0 → w b ≤ Cw * w a) (z : ∀ a, T a) :
    wnorm X s N' w (f z)
      ≤ Real.sqrt (n * n₁) * (Cw * C ^ K)
        * wnorm X s N (fun a => w a * Λ (X.sx a) * s (X.sx a) ^ ϱ) z := by
  have hC0 : 0 ≤ C := by linarith
  set y : σ → ℝ := fun a => w a * Λ (X.sx a) * s (X.sx a) ^ ϱ
    * s (X.sx a) ^ (-(X.rk (X.sx a)) : ℤ) * N a (z a) with hy
  have hy0 : ∀ a, 0 ≤ y a := fun a => by
    have := hs.pos (X.sx a); have := hw a; have := hΛ (X.sx a); have := apply_nonneg (N a) (z a)
    positivity
  set B := Cw * C ^ K with hB
  have hB0 : 0 ≤ B := by positivity
  -- componentwise bound
  have comp : ∀ b, w b * s (X.sx b) ^ (-(X.rk (X.sx b)) : ℤ) * N' b (f z b)
      ≤ ∑ a, if X.sx a ≤ X.sx b then B * y a else 0 := by
    intro b
    have hsb := hs.pos (X.sx b)
    have h1 : N' b (f z b) ≤ ∑ a, N' b (cmp f b a (z a)) := by
      rw [apply_eq_sum]; exact seminorm_sum_le _ _ _
    have hwb := hw b
    calc w b * s (X.sx b) ^ (-(X.rk (X.sx b)) : ℤ) * N' b (f z b)
        ≤ w b * s (X.sx b) ^ (-(X.rk (X.sx b)) : ℤ) * ∑ a, N' b (cmp f b a (z a)) := by gcongr
      _ = ∑ a, w b * s (X.sx b) ^ (-(X.rk (X.sx b)) : ℤ) * N' b (cmp f b a (z a)) :=
          Finset.mul_sum _ _ _
      _ ≤ _ := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases h0 : cmp f b a = 0
          · rw [h0, LinearMap.zero_apply, map_zero, mul_zero]
            split_ifs
            · exact mul_nonneg hB0 (hy0 a)
            · exact le_rfl
          · have hab := hf.loc a b h0
            rw [ite_eq_left hab]
            have h2 := hf.bound a b hab (z a)
            have hsa := hs.pos (X.sx a)
            have h3 : s (X.sx b) ^ (-(X.rk (X.sx b)) : ℤ)
                ≤ C ^ K * s (X.sx a) ^ (-(X.rk (X.sx b)) : ℤ) :=
              zpow_le_of_comparable hC hsb hsa (hs.ge _ _ hab) (hs.le _ _ hab) _
                (by have := hK b; omega)
            have h4 := hwC a b h0
            have n1 := hΛ (X.sx a); have n2 := apply_nonneg (N a) (z a); have n3 := hw a
            calc w b * s (X.sx b) ^ (-(X.rk (X.sx b)) : ℤ) * N' b (cmp f b a (z a))
                ≤ (Cw * w a) * (C ^ K * s (X.sx a) ^ (-(X.rk (X.sx b)) : ℤ))
                  * (Λ (X.sx a) * s (X.sx a) ^ (ϱ + X.rk (X.sx b) - X.rk (X.sx a) : ℤ)
                    * N a (z a)) := by gcongr
              _ = B * y a := by
                  have e : s (X.sx a) ^ (-(X.rk (X.sx b)) : ℤ)
                      * s (X.sx a) ^ (ϱ + X.rk (X.sx b) - X.rk (X.sx a) : ℤ)
                      = s (X.sx a) ^ ϱ * s (X.sx a) ^ (-(X.rk (X.sx a)) : ℤ) := by
                    rw [← zpow_add₀ hsa.ne', ← zpow_add₀ hsa.ne']
                    congr 1; ring
                  calc _ = Cw * C ^ K * (w a * Λ (X.sx a) * N a (z a))
                        * (s (X.sx a) ^ (-(X.rk (X.sx b)) : ℤ)
                          * s (X.sx a) ^ (ϱ + X.rk (X.sx b) - X.rk (X.sx a) : ℤ)) := by ring
                    _ = _ := by rw [e, hB, hy]; ring
  -- Cauchy-Schwarz over the at most `n₁` indices below `b`
  have sq : ∀ b, (w b * s (X.sx b) ^ (-(X.rk (X.sx b)) : ℤ) * N' b (f z b)) ^ 2
      ≤ n₁ * ∑ a, if X.sx a ≤ X.sx b then (B * y a) ^ 2 else 0 := by
    intro b
    have hsb := hs.pos (X.sx b)
    have h0 : 0 ≤ w b * s (X.sx b) ^ (-(X.rk (X.sx b)) : ℤ) * N' b (f z b) := by
      have := hw b; have := apply_nonneg (N' b) (f z b); positivity
    calc _ ≤ (∑ a, if X.sx a ≤ X.sx b then B * y a else 0) ^ 2 := pow_le_pow_left₀ h0 (comp b) 2
      _ = (∑ a with X.sx a ≤ X.sx b, B * y a) ^ 2 := by rw [Finset.sum_filter]
      _ ≤ #{a | X.sx a ≤ X.sx b} * ∑ a with X.sx a ≤ X.sx b, (B * y a) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ n₁ * ∑ a with X.sx a ≤ X.sx b, (B * y a) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hn₁ b) ?_
          exact Finset.sum_nonneg fun a _ => sq_nonneg (B * y a)
      _ = _ := by rw [Finset.sum_filter]
  have total : ∑ b, (w b * s (X.sx b) ^ (-(X.rk (X.sx b)) : ℤ) * N' b (f z b)) ^ 2
      ≤ (n * n₁) * B ^ 2 * ∑ a, y a ^ 2 := by
    calc _ ≤ ∑ b, n₁ * ∑ a, (if X.sx a ≤ X.sx b then (B * y a) ^ 2 else 0) :=
          Finset.sum_le_sum fun b _ => sq b
      _ = n₁ * ∑ a, ∑ b, (if X.sx a ≤ X.sx b then (B * y a) ^ 2 else 0) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = n₁ * ∑ a, #{b | X.sx a ≤ X.sx b} * (B * y a) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ n₁ * ∑ a, n * (B * y a) ^ 2 := by
          gcongr with a _
          exact_mod_cast hn a
      _ = _ := by rw [← Finset.mul_sum]; simp only [mul_pow, ← Finset.mul_sum]; ring
  unfold wnorm
  calc Real.sqrt _ ≤ Real.sqrt ((n * n₁) * B ^ 2 * ∑ a, y a ^ 2) := Real.sqrt_le_sqrt total
    _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hB0]

end Weighted

end LeanCore
