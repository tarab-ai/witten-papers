import LeanCounts.M5.Chain
import Mathlib.Data.Set.Card
/-! # The index is 2 for `N ≥ 1` and 1 for `N = 0` (Theorem 5.1)

Context: pure mathematics (matrices, linear algebra, counting). Nothing here concerns cryptography
or security.

Source: `papers/one-bound-state/one-bound-state.tex`, Theorem 5.1. By the localisation of the paper and Lemma
5.3 the index is the number of the gauge classes of zeros for which the weights of `H¹` in `(0,1)`
are only the pair `(w, 1 - w)` of the centre of mass. This statement is the definition of `index`;
it is not proved here. The number is computed here, on the matrices of the paper.

Differences to the paper. The paper takes the zeros from its Lemma 5.2 and the weights from the
Poincaré polynomials of Nakajima and Yoshioka. The proof here needs neither: a contributing zero is
irreducible, and for an irreducible one the quadratic form of Lemma 4.3 of `orientifold.tex` has the
value 1. The conditions "`w` irrational and small, `m_f` small and generic, `c` large" are explicit
in `Generic`.

* `Generic`, `index`.
* `Vac.vac₀`: the solution without strings. `Vac.vac₁`: the solution with one string from the
  D4-brane `F`.
* `Vac.contributes_iff`: a solution contributes if and only if it is equivalent to `vac₀`, or to
  `vac₁` for the largest mass.
* `index_eq`: Theorem 5.1. `nondegenerate`: `H¹(C₀) = 0` for the solutions that contribute. -/

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts

/-- The parameters which the paper chooses: `w` irrational and small, the masses small and generic,
`c` large. -/
structure Generic (k N : ℕ) (w c : ℝ) (m : Fin N → ℝ) : Prop where
  pos : 0 < w
  small : (2 * k + 1) * w < 1
  irr : Irrational w
  mass : ∀ f g, |m f - m g| < 1 - w
  gen : ∀ f g, f ≠ g → ∀ a b : ℤ, m f - m g ≠ a + b * w
  large : ∀ f, k + 2 + |m f| < c

/-- The index of `D_u` on `𝒫`, as the localisation of the paper gives it: the number of gauge
classes of zeros that contribute. -/
noncomputable def index (k N : ℕ) (w c : ℝ) (m : Fin N → ℝ) : ℕ :=
  Nat.card {S : Set (Vac (Fin k) (Fin N) w c m) //
    ∃ z : Vac (Fin k) (Fin N) w c m, z.Contributes ∧ S = {z' | z.Equiv z'}}

section
variable {k N : ℕ} {w c : ℝ} {m : Fin N → ℝ}

theorem Generic.mul_lt (h : Generic k N w c m) : k * w < 1 := by
  have := h.small; have := h.pos
  have h1 : (0 : ℝ) ≤ k * w := by positivity
  nlinarith

theorem Generic.lt_one (h : Generic k N w c m) : w < 1 := by
  have := h.small; have := h.pos
  have h1 : (0 : ℝ) ≤ k * w := by positivity
  nlinarith

theorem Generic.eq_of_mass_eq (h : Generic k N w c m) {f g : Fin N} (hfg : m f = m g) : f = g := by
  by_contra hne
  exact h.gen f g hne 0 0 (by rw [hfg]; simp)

theorem Generic.shift_pos (h : Generic k N w c m) (F : Fin N) : 2 < w + m F + c - k := by
  have := h.large F; have := neg_abs_le (m F); have := h.pos
  linarith

namespace Vac

theorem chainX_le (hw : w < 1) (x₀ : ℝ) {i j : ℕ} (h : i ≤ j) : chainX w x₀ i ≤ chainX w x₀ j := by
  have : (i : ℝ) ≤ j := by exact_mod_cast h
  rw [chainX, chainX]; nlinarith

/-- The form of a solution with one chain of eigenvalues whose strings give no weights in `(0,1)`.
(For `k = 1` the last condition is not needed.) -/
theorem exists_isChain (h : Generic k N w c m) (z : Vac (Fin k) (Fin N) w c m) {x₀ : ℝ}
    (hX : z.X = diagonal fun i : Fin k => (chainX w x₀ i : ℂ))
    (hs : 1 < k → ∀ (i : Fin k) f, inI (w + m f - chainX w x₀ i) = 0) :
    ∃ b u, IsChain z x₀ b u ∧ ∀ f, u f ≠ 0 → x₀ = w + m f := by
  have hw := h.pos
  have hw1 := h.lt_one
  -- `A = 0`
  have hA : z.A = 0 := by
    ext i j
    by_contra hne
    have h1 : chainX w x₀ i - chainX w x₀ j = w := by
      have := z.eqA; rw [hX] at this; exact lie_diagonal_iff.1 this i j hne
    have h2 : (((i : ℤ) - j : ℤ) : ℝ) + (-((i : ℤ) - j) : ℤ) * w = (0 : ℤ) + (1 : ℤ) * w := by
      rw [chainX, chainX] at h1; push_cast; linarith
    have := eq_of_irrational h.irr h2
    omega
  have hB : ∀ i j : Fin k, z.B i j ≠ 0 → (i : ℕ) = j + 1 := fun i j hne => by
    have h1 : chainX w x₀ i - chainX w x₀ j = 1 - w := by
      have := z.eqB; rw [hX] at this; exact lie_diagonal_iff.1 this i j hne
    have h2 : (((i : ℤ) - j : ℤ) : ℝ) + (-((i : ℤ) - j) : ℤ) * w = (1 : ℤ) + (-1 : ℤ) * w := by
      rw [chainX, chainX] at h1; push_cast; linarith
    have := eq_of_irrational h.irr h2
    omega
  have hI : ∀ i f, z.I i f ≠ 0 → chainX w x₀ i = w + m f := fun i f hne => by
    have := z.eqI; rw [hX] at this; exact diagonal_mul_iff.1 this i f hne
  have hJ : ∀ f i, z.J f i ≠ 0 → chainX w x₀ i = w + m f - 1 := fun f i hne => by
    have h1 := z.eqJ; rw [hX] at h1
    have h2 : -chainX w x₀ i = 1 - w - m f := mul_diagonal_iff.1 h1 f i hne
    linarith
  -- `I` lies in the first row
  have hI0 : ∀ i f, z.I i f ≠ 0 → (i : ℕ) = 0 := fun i f hne => by
    by_contra h0
    have h1 := hs (by omega) ⟨i - 1, by omega⟩ f
    have h2 : chainX w x₀ ((i : ℕ) - 1 : ℕ) = chainX w x₀ i - (1 - w) := by
      rw [chainX, chainX, Nat.cast_sub (by omega)]; push_cast; ring
    rw [h2, hI i f hne, inI_eq_one (by linarith) (by linarith)] at h1
    exact one_ne_zero h1
  -- `J = 0`
  have hJ0 : z.J = 0 := by
    ext F i
    by_contra hne
    have h1 := hJ F i hne
    -- `i` is the last index
    have h2 : (i : ℕ) + 1 = k := by
      by_contra h0
      have h3 := hs (by omega) ⟨i + 1, by omega⟩ F
      have h4 : chainX w x₀ ((i : ℕ) + 1 : ℕ) = chainX w x₀ i + (1 - w) := by
        rw [chainX, chainX]; push_cast; ring
      rw [h4, h1, inI_eq_one (by linarith) (by linarith)] at h3
      exact one_ne_zero h3
    -- all `x_j + c` are positive
    have h3 : 0 < ∑ j : Fin k, (chainX w x₀ j + c) := by
      refine Finset.sum_pos (fun j _ => ?_) ⟨i, Finset.mem_univ i⟩
      have h4 : (i : ℝ) + 1 = k := by exact_mod_cast h2
      have h5 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have h6 := h.shift_pos F
      have h7 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      rw [chainX] at h1 ⊢
      nlinarith
    have h4 := z.nsq_sub_nsq_strings hX
    have h5 := nsq_nonneg z.J
    have h6 : z.I ≠ 0 := fun h0 => by
      have h7 : nsq z.I = 0 := nsq_eq_zero_iff.2 h0
      linarith
    obtain ⟨j, g, h7⟩ : ∃ j g, z.I j g ≠ 0 := by
      by_contra! h0; exact h6 (by ext j g; exact h0 j g)
    have h8 := hI j g h7
    have h9 := chainX_le hw1 x₀ (show (j : ℕ) ≤ i by omega)
    have h10 := (abs_lt.1 (h.mass F g)).2
    linarith
  refine ⟨fun n => if hn : n + 1 < k then z.B ⟨n + 1, hn⟩ ⟨n, by omega⟩ else 0,
    fun f => if hk : 0 < k then z.I ⟨0, hk⟩ f else 0, ⟨hX, hA, ?_, ?_, hJ0⟩, fun f hf => ?_⟩
  · ext i j
    simp only [shift, of_apply]
    split_ifs with h1 h2
    · congr 1; exact Fin.ext h1
    · omega
    · by_contra hne; exact h1 (hB i j hne)
  · ext i f
    simp only [firstRow, of_apply]
    split_ifs with h1 h2
    · congr 1; exact Fin.ext h1
    · omega
    · by_contra hne; exact h1 (hI0 i f hne)
  · split_ifs at hf with hk
    · have h1 := hI _ f hf
      rw [chainX] at h1; simpa using h1
    · exact absurd rfl hf

/-! ### The two solutions -/

/-- the smallest eigenvalue of the solution without strings -/
noncomputable def start (k : ℕ) (w c : ℝ) : ℝ := -c - (1 - w) * (k - 1) / 2

theorem tail_start (k : ℕ) (w c : ℝ) (n : ℕ) :
    tail k (start k w c + c) (1 - w) n = 2 * (k - n) * (n * (1 - w)) := by
  rw [tail, start]; ring

theorem tail_start_pos (h : Generic k N w c m) {n : ℕ} (hn : 1 ≤ n) (hn' : n < k) :
    0 < tail k (start k w c + c) (1 - w) n := by
  have h1 : (n : ℝ) < k := by exact_mod_cast hn'
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 := h.lt_one
  rw [tail_start]
  exact mul_pos (by linarith) (mul_pos h2 (by linarith))

theorem tail_string_pos (h : Generic k N w c m) (F : Fin N) {n : ℕ} (hn : n < k) :
    0 < tail k (w + m F + c) (1 - w) n := by
  have h1 : (n : ℝ) + 1 ≤ k := by exact_mod_cast hn
  have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 := h.lt_one
  have h4 := h.shift_pos F
  have h5 : 0 ≤ (1 - w) * (n + k - 1) := mul_nonneg (by linarith) (by linarith)
  rw [tail]
  exact mul_pos (by linarith) (by linarith)

/-- the solution without strings: `k` D0-branes that form a bound state by themselves -/
noncomputable def vac₀ (h : Generic k N w c m) (hk : 1 ≤ k) : Vac (Fin k) (Fin N) w c m :=
  chainVac hk (start k w c) (fun _ => 0) (fun _ h => absurd rfl h) (by rw [tail_start]; simp)
    fun _ h1 h2 => (tail_start_pos h h1 h2).le

/-- the solution with one string from the D4-brane `F` -/
noncomputable def vac₁ (h : Generic k N w c m) (hk : 1 ≤ k) (F : Fin N) :
    Vac (Fin k) (Fin N) w c m :=
  chainVac hk (w + m F) (fun g => if g = F then √(tail k (w + m F + c) (1 - w) 0) else 0)
    (fun g hg => by rw [ne_eq, ite_eq_right_iff, not_forall] at hg; rw [hg.1])
    (by simp [ite_pow, Real.sq_sqrt (tail_string_pos h F hk).le])
    fun _ _ h2 => (tail_string_pos h F h2).le

theorem string_vac₀ (h : Generic k N w c m) (i : Fin k) (f : Fin N) :
    1 ≤ w + m f - 1 - chainX w (start k w c) i := by
  have h1 := h.shift_pos f
  have h2 : (i : ℝ) + 1 ≤ k := by exact_mod_cast i.2
  have h3 := h.lt_one
  have h4 := h.pos
  have h5 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have h6 : (i - (k - 1) / 2) * (1 - w) ≤ k - 1 := by nlinarith
  rw [chainX, start]
  linarith

theorem contributes_vac₀ (h : Generic k N w c m) (hk : 1 ≤ k) : (vac₀ h hk).Contributes :=
  ((chainVac_isChain ..).contributes_iff hk h.pos h.mul_lt).2 fun i f =>
    inI_eq_zero (Or.inr (by have := string_vac₀ h i f; linarith))

theorem contributes_vac₁ (h : Generic k N w c m) (hk : 1 ≤ k) {F : Fin N}
    (hF : ∀ g, m g ≤ m F) : (vac₁ h hk F).Contributes :=
  ((chainVac_isChain ..).contributes_iff hk h.pos h.mul_lt).2 fun i f => inI_eq_zero <| Or.inl <| by
    have h1 := hF f; have h2 := h.lt_one
    have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    rw [chainX]; nlinarith

/-- A solution with one chain is equivalent to one of the solutions `vac₀`, `vac₁`. -/
theorem IsChain.equiv_vac (h : Generic k N w c m) (hk : 1 ≤ k) {z : Vac (Fin k) (Fin N) w c m}
    {x₀ : ℝ} {b : ℕ → ℂ} {u : Fin N → ℂ} (hc : IsChain z x₀ b u)
    (hu : ∀ f, u f ≠ 0 → x₀ = w + m f) :
    z.Equiv (vac₀ h hk) ∨ ∃ F, x₀ = w + m F ∧ z.Equiv (vac₁ h hk F) := by
  have hn := hc.norms_eq hk 0 (Nat.zero_le k)
  rw [norms, ite_eq_left rfl] at hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases h0 : ∀ f, u f = 0
  · left
    have h1 : x₀ = start k w c := by
      simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, tail, Nat.cast_zero, sub_zero, zero_add] at hn
      have h2 : x₀ + c + (1 - w) * (k - 1) / 2 = 0 := by
        rcases mul_eq_zero.1 hn.symm with h3 | h3
        · linarith
        · exact h3
      rw [start]; linarith
    subst h1
    exact hc.equiv_chainVac hk _ _ _ (t := 1) norm_one fun g => by rw [h0]; simp
  · push Not at h0
    obtain ⟨F, hF⟩ := h0
    have h1 : ∀ g, g ≠ F → u g = 0 := fun g hg => by
      by_contra hne
      exact hg (h.eq_of_mass_eq (by linarith [hu F hF, hu g hne]))
    obtain rfl := hu F hF
    refine Or.inr ⟨F, rfl, ?_⟩
    rw [Finset.sum_eq_single F (fun g _ hg => by rw [h1 g hg]; simp) (by simp)] at hn
    obtain ⟨t, ht, ht'⟩ := RCLike.exists_norm_eq_mul_self (u F)
    refine hc.equiv_chainVac hk _ _ _ (t := t) ht fun g => ?_
    by_cases hg : g = F
    · rw [ite_eq_left hg, hg, ← ht', ← hn, Real.sqrt_sq (norm_nonneg _)]; rfl
    · rw [ite_eq_right hg, h1 g hg]; simp

/-- The solutions that contribute. -/
theorem contributes_iff (h : Generic k N w c m) (hk : 1 ≤ k) (z : Vac (Fin k) (Fin N) w c m) :
    z.Contributes ↔ z.Equiv (vac₀ h hk) ∨ ∃ F, (∀ g, m g ≤ m F) ∧ z.Equiv (vac₁ h hk F) := by
  constructor
  · intro hz
    obtain ⟨x₀, z', hzz', hX, hs⟩ := z.exists_chain hk h.pos h.small h.irr hz
    obtain ⟨b, u, hc, hu⟩ := z'.exists_isChain h hX fun _ => hs
    rcases hc.equiv_vac h hk hu with h1 | ⟨F, rfl, h1⟩
    · exact Or.inl (hzz'.trans h1)
    · refine Or.inr ⟨F, fun g => ?_, hzz'.trans h1⟩
      have h2 := hs ⟨0, hk⟩ g
      rw [chainX, inI_eq_zero_iff] at h2
      have h3 := (abs_lt.1 (h.mass g F)).2
      have h4 := h.pos
      push_cast at h2
      rcases h2 with h2 | h2 <;> linarith
  · rintro (h1 | ⟨F, hF, h1⟩)
    · exact h1.contributes_iff.1 (contributes_vac₀ h hk)
    · exact h1.contributes_iff.1 (contributes_vac₁ h hk hF)

/-- The string from a D4-brane with a smaller mass gives further weights. -/
theorem not_contributes_vac₁ (h : Generic k N w c m) (hk : 1 ≤ k) {F G : Fin N} (hFG : m F < m G) :
    ¬(vac₁ h hk F).Contributes := by
  intro h1
  have h2 := ((chainVac_isChain ..).contributes_iff hk h.pos h.mul_lt).1 h1 ⟨0, hk⟩ G
  have h3 := (abs_lt.1 (h.mass G F)).2
  have h4 := h.pos
  rw [chainX, inI_eq_one (by push_cast; linarith) (by push_cast; linarith)] at h2
  exact one_ne_zero h2

/-- For `k = 1` the `N + 1` solutions `vac₀`, `vac₁` are all solutions. -/
theorem equiv_vac_one (h : Generic 1 N w c m) (z : Vac (Fin 1) (Fin N) w c m) :
    z.Equiv (vac₀ h le_rfl) ∨ ∃ F, z.Equiv (vac₁ h le_rfl F) := by
  obtain ⟨x, z', hz, hX⟩ := z.exists_diagonal
  have h1 : z'.X = diagonal fun i : Fin 1 => (chainX w (x 0) i : ℂ) := by
    rw [hX]; congr 1; ext i; rw [Subsingleton.elim i 0, chainX]; simp
  obtain ⟨b, u, hc, hu⟩ := z'.exists_isChain h h1 fun h => absurd h (lt_irrefl 1)
  exact (hc.equiv_vac h le_rfl hu).imp hz.trans fun ⟨F, _, h2⟩ => ⟨F, hz.trans h2⟩

theorem not_equiv (h : Generic k N w c m) (hk : 1 ≤ k) (F : Fin N) :
    ¬(vac₁ h hk F).Equiv (vac₀ h hk) := by
  rintro ⟨U, hU, -, -, -, h1, -⟩
  have h2 : (vac₀ h hk).I = 0 := by
    ext i g
    change firstRow k _ i g = 0
    simp [firstRow]
  have h3 : (vac₁ h hk F).I = 0 := by
    have h4 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
    rw [← Matrix.one_mul (vac₁ h hk F).I, ← h4, Matrix.mul_assoc, ← h1, h2, Matrix.mul_zero]
  have h4 : (vac₁ h hk F).I ⟨0, hk⟩ F = (√(tail k (w + m F + c) (1 - w) 0) : ℂ) := by
    change firstRow k _ _ _ = _
    simp [firstRow]
  rw [h3, Matrix.zero_apply] at h4
  exact (Real.sqrt_pos.2 (tail_string_pos h F hk)).ne (by exact_mod_cast h4)

/-- the gauge class -/
def cls (z : Vac (Fin k) (Fin N) w c m) : Set (Vac (Fin k) (Fin N) w c m) := {z' | z.Equiv z'}

theorem cls_eq_iff {z z' : Vac (Fin k) (Fin N) w c m} : cls z = cls z' ↔ z.Equiv z' := by
  constructor
  · intro h1
    have h2 : z' ∈ cls z' := Equiv.refl z'
    rwa [← h1] at h2
  · intro h1; ext y; exact ⟨fun h2 => h1.symm.trans h2, fun h2 => h1.trans h2⟩

end Vac

/-- **Theorem 5.1**: the index is 2 for `N ≥ 1` and 1 for `N = 0`. -/
theorem index_eq (hk : 1 ≤ k) (h : Generic k N w c m) :
    index k N w c m = if N = 0 then 1 else 2 := by
  change Set.ncard {S | ∃ z : Vac (Fin k) (Fin N) w c m, z.Contributes ∧ S = Vac.cls z} = _
  by_cases hN : N = 0
  · have h1 : {S | ∃ z : Vac (Fin k) (Fin N) w c m, z.Contributes ∧ S = Vac.cls z} =
        {Vac.cls (Vac.vac₀ h hk)} := by
      ext S
      constructor
      · rintro ⟨z, hz, rfl⟩
        rcases (Vac.contributes_iff h hk z).1 hz with h1 | ⟨F, _⟩
        · exact Vac.cls_eq_iff.2 h1
        · subst hN; exact F.elim0
      · rintro rfl; exact ⟨_, Vac.contributes_vac₀ h hk, rfl⟩
    rw [h1, Set.ncard_singleton, ite_eq_left hN]
  · have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
    obtain ⟨F, hF⟩ := Finite.exists_max m
    have h1 : {S | ∃ z : Vac (Fin k) (Fin N) w c m, z.Contributes ∧ S = Vac.cls z} =
        {Vac.cls (Vac.vac₁ h hk F), Vac.cls (Vac.vac₀ h hk)} := by
      ext S
      constructor
      · rintro ⟨z, hz, rfl⟩
        rcases (Vac.contributes_iff h hk z).1 hz with h1 | ⟨F', hF', h1⟩
        · exact Or.inr (Vac.cls_eq_iff.2 h1)
        · obtain rfl := h.eq_of_mass_eq (le_antisymm (hF F') (hF' F))
          exact Or.inl (Vac.cls_eq_iff.2 h1)
      · rintro (rfl | rfl)
        · exact ⟨_, Vac.contributes_vac₁ h hk hF, rfl⟩
        · exact ⟨_, Vac.contributes_vac₀ h hk, rfl⟩
    rw [h1, Set.ncard_pair fun h2 => Vac.not_equiv h hk F (Vac.cls_eq_iff.1 h2), ite_eq_right hN]

/-- The zeros that contribute are nondegenerate: `H¹(C₀) = 0`. -/
theorem nondegenerate (h : Generic k N w c m) (z : Vac (Fin k) (Fin N) w c m)
    (hz : z.Contributes) : z.h1 0 = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Vac.h1, Module.finrank_zero_of_subsingleton, Nat.zero_sub]
  have hw := h.lt_one
  rcases (Vac.contributes_iff h hk z).1 hz with h1 | ⟨F, hF, h1⟩
  · rw [← h1.h1_eq]
    refine (Vac.chainVac_isChain ..).h1_zero hk h.irr (fun n hn => ?_)
      (fun v hv => ⟨0, fun g => ?_⟩) (fun i g _ h2 => ?_) fun i g h2 => ?_
    · exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Vac.tail_start_pos h (by omega) hn)).ne'
    · by_contra hne
      have h2 := Vac.string_vac₀ h ⟨0, hk⟩ g
      have h3 := hv g fun h0 => hne (by rw [h0, zero_mul])
      rw [Vac.chainX] at h2; push_cast at h2; linarith
    · have := Vac.string_vac₀ h i g; linarith
    · have := Vac.string_vac₀ h i g; linarith
  · rw [← h1.h1_eq]
    have hle : ∀ i : Fin k, w + m F ≤ Vac.chainX w (w + m F) i := fun i => by
      have h3 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      rw [Vac.chainX]; nlinarith
    refine (Vac.chainVac_isChain ..).h1_zero hk h.irr (fun n hn => ?_) (fun v hv => ?_)
      (fun i g hi h2 => ?_) fun i g h2 => ?_
    · exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Vac.tail_string_pos h F hn)).ne'
    · have h3 := (Real.sqrt_pos.2 (Vac.tail_string_pos h F hk)).ne'
      refine ⟨v F / (√(tail k (w + m F + c) (1 - w) 0) : ℂ), fun g => ?_⟩
      by_cases hg : g = F
      · rw [ite_eq_left hg, hg, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 h3)]
      · rw [ite_eq_right hg, Complex.ofReal_zero, mul_zero]
        by_contra hne
        exact hg (h.eq_of_mass_eq (by linarith [hv g hne]))
    · have h3 : (1 : ℝ) ≤ (i : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hi
      have h4 := (abs_lt.1 (h.mass g F)).2
      rw [Vac.chainX] at h2; nlinarith
    · have h4 := (abs_lt.1 (h.mass g F)).2
      have h5 := hle i; have h6 := h.pos
      linarith

end

end Counts
