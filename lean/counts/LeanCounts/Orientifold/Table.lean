import LeanCounts.Orientifold.Classes
/-! # The index in each case

Context: pure mathematics (matrices, linear algebra). Nothing here concerns cryptography or
security.

Source: `papers/orientifold/orientifold.tex`, Section 4, the cases (1), (2), (3), for general
forms and masses that satisfy `Forms` and `Param`; and the forms and masses of the two families of
Theorem 4.1.

* `index_strings`: one class for each flavour whose string can occur (`Occurs`).
* `index_half`: one string of mass 0. `even_of_contributes`: then no zero contributes for odd `k`.
* `index_sym`, `index_stdO`: no flavours, `Sp(k)` and `O(k)`. `even_of_contributes_det`: for the
  character `det` no zero contributes for odd `k`.
* `Generic`: the conditions on `w` and the masses in Theorem 4.1.
* `etaSp`, `nuSp`: the form and the masses for `Sp(k)`. `Generic.param_Sp`, `forms_Sp`,
  `Generic.param_O`, `forms_O`: they satisfy `Param` and `Forms`. -/

open Matrix Counts.Vac

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts
namespace Orientifold

open Counts.Orientifold.Vac

variable {E Φ : Type} [Fintype E] [DecidableEq E] [Fintype Φ] [DecidableEq Φ]

section
variable {K : Kind} {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {w : ℝ} {ν : Φ → ℝ}
  {χ : Matrix E E ℂ → ℂ}

theorem index_eq_zero (h : ∀ z : Vac g η w ν, ¬z.Contributes K χ) : index K g η w ν χ = 0 := by
  have := index_eq_card (ι := Empty) (K := K) (χ := χ) (g := g) (η := η) (w := w) (ν := ν)
    (fun i => i.elim) (fun i => i.elim) (fun z hz => absurd hz (h z)) fun i => i.elim
  rwa [Fintype.card_eq_zero] at this

theorem Param.two_mul_ne (hF : Forms K g η ν) (hw : Param E w ν) {a : Φ} (ha : ν a ≠ 0) (p q : ℤ) :
    2 * ν a ≠ p + q * w := fun h => by
  obtain ⟨b, -, hb⟩ := hF.exists_partner a
  have h1 := hw.inj a b p q (by linarith)
  rw [← h1] at hb
  exact ha (by linarith)

theorem Param.injective (hw : Param E w ν) : Function.Injective ν := fun a b h =>
  hw.inj a b 0 0 (by push_cast; linarith)

/-- the flavours whose string can occur: the mass is larger than all others, and positive for
`O(k)` -/
def Occurs (K : Kind) (ν : Φ → ℝ) (a : Φ) : Prop := ν a ≠ 0 ∧ Dominant ν a ∧ (K = .o → 0 < ν a)

/-- **Theorem 4.1, strings of mass `ν ≠ 0`**: one class for every flavour whose string can occur. -/
theorem index_strings [Nonempty E] (hF : Forms K g η ν) (hw : Param E w ν) {n : ℕ}
    (hn : Fintype.card E = 2 * n) {T₀ : Matrix (Fin n ⊕ Fin n) E ℂ} (hT : T₀ᴴ * T₀ = 1)
    (hT' : T₀ * T₀ᴴ = 1) (hg : T₀ᵀ * hypForm (Fin n) K * T₀ = g) (hχ : χ 1 = 1) (b₀ : Φ)
    (hν : K = .sp → ∃ b, ν b ≠ 0) [Fintype {a // Occurs K ν a}] :
    index K g η w ν χ = Fintype.card {a // Occurs K ν a} := by
  have hw0 := hw.pos
  have h8 := hw.eight
  have hn1 : 1 ≤ n := by have := Fintype.card_pos (α := E); omega
  have hnw : n * w < 1 := by
    have h1 := hw.small
    rw [hn] at h1; push_cast at h1
    have h2 : (0 : ℝ) ≤ n * w := mul_nonneg (Nat.cast_nonneg _) hw0.le
    linarith
  have hm : ∀ a, -(1 / 2) < ν a := fun a => by
    have := abs_lt.1 (show |ν a| < w / 2 by linarith [hw.mass a]); linarith [this.1]
  have hw1 : w < 1 := by linarith
  let S : {a // Occurs K ν a} → Vac (hypForm (Fin n) K) η w ν := fun a =>
    dbl (isHalf_string (K := K) hn1 a.1 (hm a.1) hw1 (hF.η_diag_of_ne a.2.1))
  refine index_eq_of_models S hT hT' hg (fun a => ?_) (fun a z T h U hU hUz => ?_) (fun z hz => ?_)
    fun a b U h => ?_
  · exact kappa2_string hF hn1 (hm a.1) hw1 (hF.η_diag_of_ne a.2.1) hw0
      (by linarith) hnw hw.mass hw.injective a.2.1 a.2.2.1
      a.2.2.2
  · have h1 := string_stab hn1 (hm a.1) hw1 (hF.η_diag_of_ne a.2.1) (h.conj_iso (hUz.iso hU))
    have h2 := h.eq_smul_one (c := 1) (by rw [one_smul]; exact h1)
    rw [one_smul] at h2
    rw [← conjTranspose_conjTranspose U, h2, conjTranspose_one, hχ]
  · obtain ⟨g', z', V, x, hV, hX, hF'⟩ := exists_diag z hF
    have hκ : z'.kappa2 K = 0 := by rw [← hV.kappa2_eq]; exact hz.1
    obtain ⟨i, a, hia⟩ := Vac.exists_string hF' hX hκ hw b₀
    have ha : ν a ≠ 0 := by
      cases K with
      | sp =>
        obtain ⟨b, hb⟩ := hν rfl
        intro h0
        have h1 := (exists_chain_half hF' hX hκ hw hia h0).1 b
        exact hb (h1 ▸ h0)
      | o => exact (mass_pos_o hF' hX hκ hw rfl hia).ne'
    obtain ⟨n', hn', h1, h2, T, hz'⟩ := Vac.exists_iso_string hF' hX hκ hw hia ha
    have h3 := hz'.card_eq
    rw [hn, Fintype.card_sum, Fintype.card_fin] at h3
    obtain rfl : n' = n := by omega
    exact ⟨⟨a, ha, fun b hb hb' => abs_mass_lt hF' hX hκ hw hia hb hb',
      fun hK => mass_pos_o hF' hX hκ hw hK hia⟩, _, hV.trans hz'⟩
  · have h1 := (h.I_eq_zero_iff b.1).2
    by_contra hab
    have h2 : (S b).I (Sum.inl ⟨0, hn1⟩) b.1 ≠ 0 :=
      string_ne_zero hn1 (hm b.1) hw1 (hF.η_diag_of_ne b.2.1)
    refine h2 ((h.I_eq_zero_iff b.1).1 ?_ _)
    rintro (i | i)
    · have h4 : (S a).I = top (firstRow n fun b => (oneString n w ν a.1 b : ℂ)) := rfl
      rw [h4]
      change firstRow n (fun b => (oneString n w ν a.1 b : ℂ)) i b.1 = 0
      rw [firstRow, of_apply, oneString, Pi.single_eq_of_ne fun h' => hab (Subtype.ext h'.symm)]
      simp
    · rfl

/-- One string of mass 0: a zero which contributes is the solution of a chain of length `2 p`, with
`k = 2 p`. -/
theorem exists_half [Nonempty E] {g : Matrix E E ℂ} {χ : Matrix E E ℂ → ℂ} (hF : Forms .sp g η ν)
    (hw : Param E w ν) {k : ℕ} (hk : Fintype.card E = 2 * k) {a : Φ} (hΦ : ∀ b, b = a)
    (hν : ν a = 0) (hη : ‖η a a‖ = 1) (hw0 : 0 < w) (hw1 : w < 1) (z : Vac g η w ν)
    (hz : z.Contributes .sp χ) : ∃ (p : ℕ) (_ : 0 < p) (_ : k = 2 * p)
      (T : Matrix E (Fin (2 * p) ⊕ Fin (2 * p)) ℂ),
        z.Iso T (dbl (isHalf_half (a := a) hν hη (moment_halfT p hw0 hw1))) := by
  obtain ⟨g', z', V, x, hV, hX, hF'⟩ := exists_diag z hF
  have hκ : z'.kappa2 .sp = 0 := by rw [← hV.kappa2_eq]; exact hz.1
  obtain ⟨i, b, hib⟩ := Vac.exists_string hF' hX hκ hw a
  obtain rfl := hΦ b
  obtain ⟨p, hp, h1, h2, T, hT⟩ := exists_iso_half hF' hX hκ hw hib hν hη
  have h3 := hT.card_eq
  rw [hk, Fintype.card_sum, Fintype.card_fin] at h3
  exact ⟨p, hp, by omega, _, hV.trans hT⟩

/-- One string of mass 0: a zero contributes only if `k` is even. -/
theorem even_of_contributes [Nonempty E] {g : Matrix E E ℂ} {χ : Matrix E E ℂ → ℂ}
    (hF : Forms .sp g η ν) (hw : Param E w ν) {k : ℕ} (hk : Fintype.card E = 2 * k) {a : Φ}
    (hΦ : ∀ b, b = a) (hν : ν a = 0) (hη : ‖η a a‖ = 1) (z : Vac g η w ν)
    (hz : z.Contributes .sp χ) : Even k := by
  obtain ⟨p, -, h1, -⟩ :=
    exists_half hF hw hk hΦ hν hη hw.pos (by linarith [hw.pos, hw.eight]) z hz
  exact ⟨p, by omega⟩

/-- **Theorem 4.1, one string of mass 0**: one class if `k` is even, none if `k` is odd. -/
theorem index_half [Nonempty E] {g : Matrix E E ℂ} {χ : Matrix E E ℂ → ℂ} (hF : Forms .sp g η ν)
    (hw : Param E w ν) {k : ℕ} (hk : Fintype.card E = 2 * k)
    (hT₀ : ∃ T₀ : Matrix (Fin k ⊕ Fin k) E ℂ, T₀ᴴ * T₀ = 1 ∧ T₀ * T₀ᴴ = 1 ∧
      T₀ᵀ * hypForm (Fin k) .sp * T₀ = g) (hχ : χ 1 = 1) {a : Φ}
    (hΦ : ∀ b, b = a) (hν : ν a = 0) (hη : ‖η a a‖ = 1) :
    index .sp g η w ν χ = if Even k then 1 else 0 := by
  have hw0 := hw.pos
  have h8 := hw.eight
  have hw1 : w < 1 := by linarith
  split_ifs with he
  · obtain ⟨p, hp⟩ := he
    obtain rfl : k = 2 * p := by omega
    have hp0 : 0 < p := by have := Fintype.card_pos (α := E); omega
    obtain ⟨T₀, hT, hT', hg⟩ := hT₀
    have hpw : (4 * p + 1) * w < 1 := by
      have h1 := hw.small
      rw [hk] at h1; push_cast at h1
      have h2 : (0 : ℝ) ≤ p * w := mul_nonneg (Nat.cast_nonneg _) hw0.le
      linarith
    let S : Unit → Vac (hypForm (Fin (2 * p)) .sp) η w ν := fun _ =>
      dbl (isHalf_half (a := a) hν hη (moment_halfT p hw0 hw1))
    have := index_eq_of_models (K := .sp) (χ := χ) S hT hT' hg
      (fun _ => kappa2_half hp0 hΦ hν hη (moment_halfT p hw0 hw1) hw0 (by linarith) hpw)
      (fun _ z T h U hU hUz => ?_) (fun z hz => ?_) fun _ _ _ _ => rfl
    · rwa [Fintype.card_unit] at this
    · have h1 := half_stab hp0 hν hη (moment_halfT p hw0 hw1) hw.irr (h.conj_iso (hUz.iso hU))
      have h2 := h.eq_smul_one (c := 1) (by rw [one_smul]; exact h1)
      rw [one_smul] at h2
      rw [← conjTranspose_conjTranspose U, h2, conjTranspose_one, hχ]
    · obtain ⟨p', hp', h1, T, hz'⟩ := exists_half hF hw hk hΦ hν hη hw0 hw1 z hz
      obtain rfl : p' = p := by omega
      exact ⟨(), T, hz'⟩
  · exact index_eq_zero fun z hz => he (even_of_contributes hF hw hk hΦ hν hη z hz)

/-- **Theorem 4.1 for `Sp(k)` without flavours**: one class. -/
theorem index_sym [Nonempty E] [IsEmpty Φ] {g : Matrix E E ℂ} (hF : Forms .sp g η ν)
    (hw : Param E w ν) {k : ℕ} (hk : Fintype.card E = 2 * k) {T₀ : Matrix (Fin k ⊕ Fin k) E ℂ}
    (hT : T₀ᴴ * T₀ = 1) (hT' : T₀ * T₀ᴴ = 1) (hg : T₀ᵀ * hypForm (Fin k) .sp * T₀ = g) :
    index .sp g η w ν (fun _ => 1) = 1 := by
  have hw0 := hw.pos
  have h8 := hw.eight
  have hw1 : w < 1 := by linarith
  have hk1 : 1 ≤ k := by have := Fintype.card_pos (α := E); omega
  have hkw : k * w < 1 := by
    have h1 := hw.small
    rw [hk] at h1; push_cast at h1
    have h2 : (0 : ℝ) ≤ k * w := mul_nonneg (Nat.cast_nonneg _) hw0.le
    linarith
  refine index_eq_of_models (fun _ : Unit => dbl (isHalf_sym .sp η ν hk1 hw1)) hT hT' hg
    (fun _ => kappa2_sym hk1 hw1 hw0 (by linarith) hkw) (fun _ _ _ _ _ _ _ => rfl)
    (fun z hz => ?_) fun _ _ _ _ => rfl
  obtain ⟨g', z', V, x, hV, hX, hF'⟩ := exists_diag z hF
  have hκ : z'.kappa2 .sp = 0 := by rw [← hV.kappa2_eq]; exact hz.1
  obtain ⟨n, hn, h1, T, hz'⟩ := exists_iso_sym hF' hX hκ hw (by ext i a; exact isEmptyElim a)
  have h3 := hz'.card_eq
  rw [hk, Fintype.card_sum, Fintype.card_fin] at h3
  obtain rfl : n = k := by omega
  exact ⟨(), _, hV.trans hz'⟩

/-- `O(k)₋` without flavours: a zero contributes only if `k` is even, since `-1` fixes every zero
and has the determinant `(-1)^k`. -/
theorem even_of_contributes_det [IsEmpty Φ] {k : ℕ}
    (z : Vac (1 : Matrix (Fin k) (Fin k) ℂ) η w ν) (hz : z.Contributes .o Matrix.det) :
    Even k := by
  by_contra hc
  have h1 := hz.2 (-1) ⟨by rw [mem_unitaryGroup_iff]; simp, by simp⟩ (by
    have hI : z.I = 0 := by ext i a; exact isEmptyElim a
    simp [Vac.Moves, hI])
  rw [det_neg, det_one, mul_one, Fintype.card_fin, (Nat.not_even_iff_odd.1 hc).neg_one_pow] at h1
  norm_num at h1

/-- **Theorem 4.1 for `O(k)` without flavours**: one class, with the stabilizer `±1`. -/
theorem index_stdO [IsEmpty Φ] {k : ℕ} (hk : 1 ≤ k)
    (hF : Forms .o (1 : Matrix (Fin k) (Fin k) ℂ) η ν)
    (hw : Param (Fin k) w ν) (minus : Bool) :
    index .o (1 : Matrix (Fin k) (Fin k) ℂ) η w ν (if minus then Matrix.det else fun _ => 1) =
      if minus = false then 1 else if Even k then 1 else 0 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hw0 := hw.pos
  have h8 := hw.eight
  have hw1 : w < 1 := by linarith
  have hkw : k * w < 1 := by
    have h1 := hw.small
    rw [Fintype.card_fin] at h1
    have h2 : (0 : ℝ) ≤ k * w := mul_nonneg (Nat.cast_nonneg _) hw0.le
    linarith
  obtain ⟨T₀, hT, hT', hg⟩ := exists_transport (revForm_transpose k) (revForm_conjTranspose k)
    (revForm_mul_self k) (Equiv.refl (Fin k))
  by_cases hc : minus = true ∧ ¬Even k
  · obtain ⟨rfl, hc⟩ := hc
    have h0 : (if true = false then 1 else if Even k then 1 else 0) = 0 := by simp [hc]
    rw [h0]
    exact index_eq_zero fun z hz => hc (even_of_contributes_det z hz)
  · have h0 : (if minus = false then 1 else if Even k then 1 else 0) = 1 := by
      cases minus
      · rfl
      · simp only [true_and, not_not] at hc; simp [hc]
    rw [h0]
    refine index_eq_of_models (fun _ : Unit => stdO η ν hk hw1) hT hT' hg
      (fun _ => stdO_kappa2 η ν hk hw1 hw0 (by linarith) hkw) (fun _ z T h U hU hUz => ?_)
      (fun z hz => ?_) fun _ _ _ _ => rfl
    · cases minus with
      | false => rfl
      | true =>
        simp only [true_and, not_not] at hc
        obtain ⟨c, hc1, hc2⟩ := stdO_stab hk hw1 (h.conj_iso (hUz.iso hU))
        have h2 := h.eq_smul_one hc2
        have h3 : U = star c • 1 := by
          rw [← conjTranspose_conjTranspose U, h2, conjTranspose_smul, conjTranspose_one]
        obtain ⟨m, hm⟩ := hc
        have h4 : star c * star c = 1 := by rw [← star_mul', hc1, star_one]
        simp only [ite_true]
        rw [h3, det_smul, det_one, mul_one, Fintype.card_fin, hm, pow_add, ← mul_pow, h4, one_pow]
    · obtain ⟨g', z', V, x, hV, hX, hF'⟩ := exists_diag z hF
      have hκ : z'.kappa2 .o = 0 := by rw [← hV.kappa2_eq]; exact hz.1
      obtain ⟨n, hn, h1, T, hz'⟩ := exists_iso_stdO hF' hX hκ hw
      have h3 := hz'.card_eq
      rw [Fintype.card_fin, Fintype.card_fin] at h3
      obtain rfl : n = k := h3.symm
      exact ⟨(), _, hV.trans hz'⟩

end

/-! ### The flavours of the two families -/

/-- The conditions on `w` and the masses `m` in Theorem 4.1, for matrices of size `d` and `n`
masses. The paper only asks for a small `w` and for generic masses `0 < m f ≪ w`. The proof here
works with the explicit bounds `(4 d + 4) w < 1` and `2 m f < w`; "generic" means that the masses
and their negatives are different modulo `ℤ + ℤ w`, and different from 0. Explicit numbers are in
`LeanCounts.Examples.Orientifold`. -/
structure Generic (d n : ℕ) (w : ℝ) (m : Fin n → ℝ) : Prop where
  pos : 0 < w
  small : (4 * d + 4) * w < 1
  irr : Irrational w
  mpos : ∀ f, 0 < m f
  msmall : ∀ f, 2 * m f < w
  gen : ∀ f f', f ≠ f' → ∀ a b : ℤ, m f - m f' ≠ a + b * w
  gen' : ∀ f f', ∀ a b : ℤ, m f + m f' ≠ a + b * w

/-- the flavour form of `SO(M)`, `M = 2r + o` -/
def etaSp (r o : ℕ) : Matrix ((Fin r ⊕ Fin r) ⊕ Fin o) ((Fin r ⊕ Fin r) ⊕ Fin o) ℂ :=
  fromBlocks (fromBlocks 0 1 1 0) 0 0 1

/-- the masses `± m f`, and `0` if `M` is odd -/
def nuSp {r : ℕ} (o : ℕ) (m : Fin r → ℝ) : (Fin r ⊕ Fin r) ⊕ Fin o → ℝ :=
  Sum.elim (Sum.elim m fun f => -m f) fun _ => 0

section
variable {d r o : ℕ} {w : ℝ} {m : Fin r → ℝ}

theorem Generic.param_Sp (h : Generic d r w m) (ho : o ≤ 1) (hE : Fintype.card E = d) :
    Param E w (nuSp o m) where
  pos := h.pos
  small := by rw [hE]; exact h.small
  irr := h.irr
  mass := by
    rintro ((f | f) | f)
    · change 2 * |m f| < w; rw [abs_of_pos (h.mpos f)]; exact h.msmall f
    · change 2 * |-m f| < w; rw [abs_neg, abs_of_pos (h.mpos f)]; exact h.msmall f
    · change 2 * |(0 : ℝ)| < w; rw [abs_zero, mul_zero]; exact h.pos
  inj := by
    have h0 : ∀ f (p q : ℤ), m f ≠ p + q * w := fun f p q hf =>
      h.gen' f f (2 * p) (2 * q) (by rw [hf]; push_cast; ring)
    have h1 : ∀ f f' (p q : ℤ), m f - m f' = p + q * w → f = f' := fun f f' p q hf =>
      by_contra fun hne => h.gen f f' hne p q hf
    rintro ((f | f) | f) ((f' | f') | f') p q hpq <;>
      simp only [nuSp, Sum.elim_inl, Sum.elim_inr] at hpq
    · rw [h1 f f' p q hpq]
    · exact absurd (by linarith) (h.gen' f f' p q)
    · exact absurd (by linarith) (h0 f p q)
    · exact absurd (by push_cast; linarith) (h.gen' f f' (-p) (-q))
    · rw [h1 f' f p q (by linarith)]
    · exact absurd (by push_cast; linarith) (h0 f (-p) (-q))
    · exact absurd (by push_cast; linarith) (h0 f' (-p) (-q))
    · exact absurd (by linarith) (h0 f' p q)
    · congr 1; ext; omega

theorem forms_Sp (k r o : ℕ) (m : Fin r → ℝ) :
    Forms .sp (Matrix.J (Fin k) ℂ) (etaSp r o) (nuSp o m) where
  g_tr := by rw [Matrix.J_transpose, Kind.sign]; simp
  g_unit := by
    rw [← hypForm_sp, hypForm, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [Kind.sign]
  η_tr := by
    rw [etaSp, fromBlocks_transpose, fromBlocks_transpose, Kind.sign]; simp
  η_unit := by
    rw [etaSp, fromBlocks_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply,
      fromBlocks_multiply]
    simp
  η_ν := by
    rintro ((f | f) | f) ((f' | f') | f') hne
    · exact absurd rfl hne
    · by_cases hf : f = f'
      · simp [nuSp, hf]
      · exact absurd (by simp [etaSp, hf]) hne
    · exact absurd rfl hne
    · by_cases hf : f = f'
      · simp [nuSp, hf]
      · exact absurd (by simp [etaSp, hf]) hne
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact absurd rfl hne
    · exact absurd rfl hne
    · simp [nuSp]

theorem Generic.param_O {N : ℕ} {m : Fin N → ℝ} (h : Generic d N w m) (hE : Fintype.card E = d) :
    Param E w (Sum.elim m fun f => -m f) where
  pos := h.pos
  small := by rw [hE]; exact h.small
  irr := h.irr
  mass := by
    rintro (f | f)
    · change 2 * |m f| < w; rw [abs_of_pos (h.mpos f)]; exact h.msmall f
    · change 2 * |-m f| < w; rw [abs_neg, abs_of_pos (h.mpos f)]; exact h.msmall f
  inj := by
    have h1 : ∀ f f' (p q : ℤ), m f - m f' = p + q * w → f = f' := fun f f' p q hf =>
      by_contra fun hne => h.gen f f' hne p q hf
    rintro (f | f) (f' | f') p q hpq <;> simp only [Sum.elim_inl, Sum.elim_inr] at hpq
    · rw [h1 f f' p q hpq]
    · exact absurd (by linarith) (h.gen' f f' p q)
    · exact absurd (by push_cast; linarith) (h.gen' f f' (-p) (-q))
    · rw [h1 f' f p q (by linarith)]

theorem forms_O (k N : ℕ) (m : Fin N → ℝ) :
    Forms .o (1 : Matrix (Fin k) (Fin k) ℂ) (Matrix.J (Fin N) ℂ) (Sum.elim m fun f => -m f) where
  g_tr := by rw [transpose_one, Kind.sign]; simp
  g_unit := by rw [conjTranspose_one, Matrix.one_mul]
  η_tr := by rw [Matrix.J_transpose, Kind.sign]; simp
  η_unit := by
    rw [← hypForm_sp, hypForm, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [Kind.sign]
  η_ν := by
    rintro (f | f) (f' | f') hne
    · exact absurd rfl hne
    · by_cases hf : f = f'
      · simp [hf]
      · exact absurd (by simp [Matrix.J, hf]) hne
    · by_cases hf : f = f'
      · simp [hf]
      · exact absurd (by simp [Matrix.J, hf]) hne
    · exact absurd rfl hne

/-! ### The largest mass -/

omit [Fintype Φ] [DecidableEq Φ] in
theorem Dominant.eq {ν : Φ → ℝ} {a a' : Φ} (h : Dominant ν a) (h' : Dominant ν a') (ha : 0 < ν a)
    (ha' : 0 < ν a') : a = a' := by
  by_contra hne
  have h1 := h a' (Ne.symm hne) (by linarith)
  have h2 := h' a hne (by linarith)
  rw [abs_of_pos ha'] at h1
  rw [abs_of_pos ha] at h2
  linarith

end

end Orientifold
end Counts
