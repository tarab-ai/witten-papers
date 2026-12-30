import LeanCounts.Orientifold.Table
/-! # The index of the orientifold models (Theorem 4.1)

Context: pure mathematics (matrices, linear algebra). Nothing here concerns cryptography or
security.

Source: `papers/orientifold/orientifold.tex`, Theorem 4.1.

* `index_Sp`: for `Sp(k)` with `M` half-hypermultiplets the index is 1 for `M = 0`; 1 or 0 for
  `M = 1` and `k` even or odd; 2 for `M = 2`; 1 for `M ≥ 3`.
* `index_O`: for `O(k)₊` without strings it is 1; for `O(k)₋` without strings and for `O(k)±` with
  strings it is 1 or 0 for `k` even or odd.
* `finite_classes_Sp`, `finite_classes_O`: the set of the classes that are counted is finite. So the
  value 0 means that there is no class.
* `nondegenerate_Sp`, `nondegenerate_O`: all zeros with `ϰ = 0` satisfy `H¹(C₀) = 0`, as Lemma 4.2
  asks.

Lemma 4.2, that is, the analysis which says which zeros contribute to the index of the operator, is
the definition of `Vac.Contributes` and `index`. Lemma 5.2 of the M5 paper, which the paper uses in
case (1), is not used and not assumed. -/

open Matrix Counts.Vac

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

namespace Counts
namespace Orientifold

open Counts.Orientifold.Vac

section
variable {d r o : ℕ} {w : ℝ} {m : Fin r → ℝ}

/-- The flavour with the largest mass occurs. -/
theorem occurs_max (h : Generic d r w m) {K : Kind} {f₀ : Fin r} (hf₀ : ∀ f, m f ≤ m f₀) :
    Occurs K (nuSp o m) (Sum.inl (Sum.inl f₀)) := by
  have hlt : ∀ f, f ≠ f₀ → m f < m f₀ := fun f hf => lt_of_le_of_ne (hf₀ f) fun h1 =>
    h.gen f f₀ hf 0 0 (by rw [h1]; simp)
  refine ⟨(h.mpos f₀).ne', ?_, fun _ => h.mpos f₀⟩
  rintro ((f | f) | f) hb hb'
  · change |m f| < m f₀
    rw [abs_of_pos (h.mpos f)]; exact hlt f fun h1 => hb (by rw [h1])
  · change |-m f| < m f₀
    rw [abs_neg, abs_of_pos (h.mpos f)]
    exact hlt f fun h1 => hb' (by rw [h1]; rfl)
  · change |(0 : ℝ)| < m f₀
    rw [abs_zero]; exact h.mpos f₀

/-- `Sp(k)` with one half-hypermultiplet: a zero contributes only if `k` is even. -/
theorem even_of_contributes_Sp {k : ℕ} (hk : 1 ≤ k) {w : ℝ} {m : Fin 0 → ℝ}
    (h : Generic (2 * k) 0 w m) {χ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ → ℂ}
    (z : Vac (Matrix.J (Fin k) ℂ) (etaSp 0 1) w (nuSp 1 m)) (hz : z.Contributes .sp χ) :
    Even k := by
  have : Nonempty (Fin k ⊕ Fin k) := ⟨Sum.inl ⟨0, hk⟩⟩
  have hE : Fintype.card (Fin k ⊕ Fin k) = 2 * k := by
    rw [Fintype.card_sum, Fintype.card_fin, two_mul]
  exact even_of_contributes (forms_Sp k 0 1 m) (h.param_Sp le_rfl hE) hE (a := Sum.inr 0)
    (by rintro ((f | f) | f); · exact f.elim0
        · exact f.elim0
        · congr 1; exact Subsingleton.elim _ _) rfl (by simp [etaSp]) z hz

/-- **Theorem 4.1 for `Sp(k)`** with `M = 2r + o` half-hypermultiplets, `o ≤ 1`. The classes that
are counted are a finite set (`finite_classes_Sp`). -/
theorem index_Sp {k r o : ℕ} (hk : 1 ≤ k) (ho : o ≤ 1) {w : ℝ} {m : Fin r → ℝ}
    (h : Generic (2 * k) r w m) :
    index .sp (Matrix.J (Fin k) ℂ) (etaSp r o) w (nuSp o m) (fun _ => 1) =
      if 2 * r + o = 0 then 1 else if 2 * r + o = 1 then (if Even k then 1 else 0)
      else if 2 * r + o = 2 then 2 else 1 := by
  classical
  have : Nonempty (Fin k ⊕ Fin k) := ⟨Sum.inl ⟨0, hk⟩⟩
  have hE : Fintype.card (Fin k ⊕ Fin k) = 2 * k := by
    rw [Fintype.card_sum, Fintype.card_fin, two_mul]
  have hw := h.param_Sp (E := Fin k ⊕ Fin k) ho hE
  have hF := forms_Sp k r o m
  have hT : (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ)ᴴ * 1 = 1 := by simp
  have hT' : (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ) * 1ᴴ = 1 := by simp
  have hg : (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ)ᵀ * hypForm (Fin k) .sp * 1 =
      Matrix.J (Fin k) ℂ := by rw [hypForm_sp]; simp
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain rfl | rfl : o = 0 ∨ o = 1 := by omega
    · exact index_sym hF hw hE hT hT' hg
    · exact index_half hF hw hE ⟨1, hT, hT', hg⟩ rfl (a := Sum.inr 0)
        (by rintro ((f | f) | f); · exact f.elim0
            · exact f.elim0
            · congr 1; exact Subsingleton.elim _ _) rfl (by simp [etaSp])
  · have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    obtain ⟨f₀, hf₀⟩ := Finite.exists_max m
    rw [index_strings hF hw hE hT hT' hg rfl (Sum.inl (Sum.inl f₀)) fun _ =>
      ⟨Sum.inl (Sum.inl f₀), (h.mpos f₀).ne'⟩, ite_eq_right (by omega), ite_eq_right (by omega)]
    split_ifs with h2
    · obtain rfl : r = 1 := by omega
      obtain rfl : o = 0 := by omega
      have hall : ∀ a, Occurs .sp (nuSp 0 m) a := by
        rintro ((f | f) | f)
        · exact occurs_max h fun f' => by rw [Subsingleton.elim f' f]
        · refine ⟨neg_ne_zero.2 (h.mpos f).ne', ?_, fun h3 => by cases h3⟩
          rintro ((f' | f') | f') hb hb'
          · exact absurd (by rw [Subsingleton.elim f' f]; simp [nuSp]) hb'
          · exact absurd (by rw [Subsingleton.elim f' f]) hb
          · exact f'.elim0
        · exact f.elim0
      rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hall)]; rfl
    · refine Fintype.card_eq_one_iff.2 ⟨⟨_, occurs_max h hf₀⟩, ?_⟩
      rintro ⟨(f | f) | f, ha⟩
      · exact Subtype.ext (ha.2.1.eq (occurs_max (K := .sp) h hf₀).2.1 (h.mpos f) (h.mpos f₀))
      · exfalso
        have hneg : nuSp o m (Sum.inl (Sum.inr f)) < 0 := neg_neg_iff_pos.2 (h.mpos f)
        by_cases ho' : o = 1
        · subst ho'
          have h3 := ha.2.1 (Sum.inr 0) (by simp) fun h4 => (h.mpos f).ne' (by
            simpa [nuSp] using h4.symm)
          linarith [abs_nonneg (nuSp 1 m (Sum.inr 0))]
        · obtain ⟨f', hf'⟩ : ∃ f', f' ≠ f := by
            have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 (by omega)
            exact exists_ne f
          have h3 := ha.2.1 (Sum.inl (Sum.inl f')) (by simp) fun h4 =>
            h.gen f' f hf' 0 0 (by
              have h5 : m f' = m f := by simpa [nuSp] using h4
              rw [h5]; simp)
          linarith [abs_nonneg (nuSp o m (Sum.inl (Sum.inl f')))]
      · exact absurd rfl ha.1

/-- The classes counted by `index_Sp` are a finite set. -/
theorem finite_classes_Sp {k r o : ℕ} (hk : 1 ≤ k) (ho : o ≤ 1) {w : ℝ} {m : Fin r → ℝ}
    (h : Generic (2 * k) r w m) :
    Finite (Classes .sp (Matrix.J (Fin k) ℂ) (etaSp r o) w (nuSp o m) fun _ => 1) := by
  refine finite_classes fun h0 z hz => ?_
  rw [index_Sp hk ho h] at h0
  have h1 : 2 * r + o = 1 ∧ ¬Even k := by split_ifs at h0; simp_all
  obtain rfl : r = 0 := by omega
  obtain rfl : o = 1 := by omega
  exact h1.2 (even_of_contributes_Sp hk h z hz)

/-- `O(k)` with strings: a zero contributes only if `k` is even. -/
theorem even_of_contributes_O {k N : ℕ} (hk : 1 ≤ k) (hN : 0 < N) {w : ℝ} {m : Fin N → ℝ}
    (h : Generic k N w m) {χ : Matrix (Fin k) (Fin k) ℂ → ℂ}
    (z : Vac (1 : Matrix (Fin k) (Fin k) ℂ) (Matrix.J (Fin N) ℂ) w (Sum.elim m fun f => -m f))
    (hz : z.Contributes .o χ) : Even k := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hw := h.param_O (E := Fin k) (Fintype.card_fin k)
  obtain ⟨g', z', V, x, hV, hX, hF'⟩ := exists_diag z (forms_O k N m)
  have hκ : z'.kappa2 .o = 0 := by rw [← hV.kappa2_eq]; exact hz.1
  obtain ⟨i, a, hia⟩ := Vac.exists_string hF' hX hκ hw (Sum.inl ⟨0, hN⟩)
  obtain ⟨n, _, _, _, T, hT⟩ := Vac.exists_iso_string hF' hX hκ hw hia
    (mass_pos_o hF' hX hκ hw rfl hia).ne'
  have h3 := hT.card_eq
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h3
  exact ⟨n, h3⟩

/-- **Theorem 4.1 for `O(k)`** with `2N` half-hypermultiplets; `minus` is `O(k)₋`, the
representation with the character `det`. The classes that are counted are a finite set
(`finite_classes_O`). -/
theorem index_O {k N : ℕ} (hk : 1 ≤ k) (minus : Bool) {w : ℝ} {m : Fin N → ℝ}
    (h : Generic k N w m) :
    index .o (1 : Matrix (Fin k) (Fin k) ℂ) (Matrix.J (Fin N) ℂ) w (Sum.elim m fun f => -m f)
        (if minus then Matrix.det else fun _ => 1) =
      if N = 0 ∧ minus = false then 1 else if Even k then 1 else 0 := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hw := h.param_O (E := Fin k) (Fintype.card_fin k)
  have hF := forms_O k N m
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [index_stdO hk hF hw minus]; simp
  · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    obtain ⟨f₀, hf₀⟩ := Finite.exists_max m
    rw [ite_eq_right (c := N = 0 ∧ minus = false) (by omega)]
    by_cases he : Even k
    · rw [ite_eq_left he]
      obtain ⟨n, rfl⟩ := he
      obtain ⟨T₀, hT, hT', hg⟩ := exists_transport (P := hypForm (Fin n) .o)
        (by rw [hypForm, fromBlocks_transpose, Kind.sign]; simp)
        (by rw [hypForm, fromBlocks_conjTranspose, Kind.sign]; simp)
        (by rw [hypForm, fromBlocks_multiply, Kind.sign]; simp) finSumFinEquiv.symm
      rw [index_strings hF hw (by rw [Fintype.card_fin, two_mul]) hT hT' hg
        (by cases minus <;> simp) (Sum.inl f₀) fun h => by cases h]
      have hocc : Occurs .o (Sum.elim m fun f => -m f) (Sum.inl f₀) := by
        have h1 := occurs_max (o := 0) (K := .o) h hf₀
        refine ⟨h1.1, ?_, h1.2.2⟩
        rintro (f | f) hb hb'
        · exact h1.2.1 (Sum.inl (Sum.inl f)) (fun h2 => hb (by simpa using h2)) hb'
        · exact h1.2.1 (Sum.inl (Sum.inr f)) (by simp) hb'
      refine Fintype.card_eq_one_iff.2 ⟨⟨_, hocc⟩, ?_⟩
      rintro ⟨f | f, ha⟩
      · exact Subtype.ext (ha.2.1.eq hocc.2.1 (h.mpos f) (h.mpos f₀))
      · have h1 := ha.2.2 rfl
        have h2 := h.mpos f
        simp only [Sum.elim_inr] at h1
        linarith
    · rw [ite_eq_right he]
      exact index_eq_zero fun z hz => he (even_of_contributes_O hk hN h z hz)

/-- The classes counted by `index_O` are a finite set. -/
theorem finite_classes_O {k N : ℕ} (hk : 1 ≤ k) (minus : Bool) {w : ℝ} {m : Fin N → ℝ}
    (h : Generic k N w m) :
    Finite (Classes .o (1 : Matrix (Fin k) (Fin k) ℂ) (Matrix.J (Fin N) ℂ) w
      (Sum.elim m fun f => -m f) (if minus then Matrix.det else fun _ => 1)) := by
  refine finite_classes fun h0 z hz => ?_
  rw [index_O hk minus h] at h0
  have h1 : ¬(N = 0 ∧ minus = false) ∧ ¬Even k := by split_ifs at h0; simp_all
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · cases minus
    · exact h1.1 ⟨rfl, rfl⟩
    · exact h1.2 (even_of_contributes_det z hz)
  · exact h1.2 (even_of_contributes_O hk hN h z hz)

theorem Forms.norm_diag {E Φ : Type} [Fintype E] [DecidableEq E] [Fintype Φ] [DecidableEq Φ]
    {K : Kind} {g : Matrix E E ℂ} {η : Matrix Φ Φ ℂ} {ν : Φ → ℝ} (hF : Forms K g η ν) {a : Φ}
    (hΦ : ∀ b, b = a) : ‖η a a‖ = 1 := by
  have h1 := congrFun₂ hF.η_unit a a
  rw [Matrix.mul_apply, Finset.sum_eq_single a (fun b _ hb => absurd (hΦ b) hb) (by simp),
    conjTranspose_apply, Matrix.one_apply_eq, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at h1
  have h2 : ‖η a a‖ ^ 2 = 1 := by exact_mod_cast h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- **Theorem 4.1, last statement**: for `Sp(k)` the zeros with `ϰ = 0` are nondegenerate. -/
theorem nondegenerate_Sp {k r o : ℕ} (ho : o ≤ 1) {w : ℝ} {m : Fin r → ℝ}
    (h : Generic (2 * k) r w m)
    (z : Vac (Matrix.J (Fin k) ℂ) (etaSp r o) w (nuSp o m)) (hz : z.kappa2 .sp = 0) :
    z.Nondegenerate := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : ∀ M N : Matrix (Fin 0 ⊕ Fin 0) (Fin 0 ⊕ Fin 0) ℂ, M = N := fun M N => by
      ext i; exact isEmptyElim i
    exact fun a b i _ _ _ _ _ _ => ⟨0, h0 _ _, h0 _ _, h0 _ _, h0 _ _, by
      ext i; exact isEmptyElim i⟩
  have : Nonempty (Fin k ⊕ Fin k) := ⟨Sum.inl ⟨0, hk⟩⟩
  have hE : Fintype.card (Fin k ⊕ Fin k) = 2 * k := by
    rw [Fintype.card_sum, Fintype.card_fin, two_mul]
  have hw := h.param_Sp (E := Fin k ⊕ Fin k) ho hE
  have hF := forms_Sp k r o m
  have hw0 := hw.pos
  have h8 := hw.eight
  obtain ⟨g', z', V, x, hV, hX, hF'⟩ := exists_diag z hF
  have hκ : z'.kappa2 .sp = 0 := by rw [← hV.kappa2_eq]; exact hz
  refine hV.nondegenerate ?_
  rcases isEmpty_or_nonempty ((Fin r ⊕ Fin r) ⊕ Fin o) with hΦ | ⟨⟨b₀⟩⟩
  · obtain ⟨n, hn, h1, T, hT⟩ := exists_iso_sym hF' hX hκ hw (by ext i a; exact isEmptyElim a)
    refine hT.nondegenerate (nondegenerate_noStrings (hT.forms hF') (dbl_X _) ?_ h1 ?_)
    · change upper 0 = 0
      rw [upper, fromBlocks_zero]
    · have key : ∀ i : Fin n ⊕ Fin n, ∃ j : Fin n,
          Sum.elim (fun i : Fin n => chainX w (symX n w) i)
            (fun i : Fin n => -chainX w (symX n w) i) i = chainX w (symX n w) j := by
        rintro (i | i)
        · exact ⟨i, rfl⟩
        · exact ⟨i.rev, (symX_rev w i).symm⟩
      intro i j hij
      obtain ⟨l, hl⟩ := key i
      obtain ⟨l', hl'⟩ := key j
      rw [hl, hl', chainX, chainX] at hij
      have := eq_zero_of_irrational hw.irr (a := (l : ℤ) - l') (b := (l' : ℤ) - l - 1)
        (by push_cast; linarith)
      omega
  · obtain ⟨i, a, hia⟩ := Vac.exists_string hF' hX hκ hw b₀
    by_cases ha : nuSp o m a = 0
    · have hΦ := (exists_chain_half hF' hX hκ hw hia ha).1
      have hη := hF.norm_diag hΦ
      obtain ⟨p, hp, h1, h2, T, hT⟩ := Vac.exists_iso_half hF' hX hκ hw hia ha hη
      exact hT.nondegenerate (nondegenerate_half hp ha hη (moment_halfT p h1 h2) hw.irr hΦ)
    · obtain ⟨n, hn, h1, h2, T, hT⟩ := Vac.exists_iso_string hF' hX hκ hw hia ha
      exact hT.nondegenerate
        (nondegenerate_string hn h1 h2 (hF.η_diag_of_ne ha) hw0 hw.irr (by linarith) hw.mass
        hw.injective (hw.two_mul_ne hF ha))

/-- The same for `O(k)`. -/
theorem nondegenerate_O {k N : ℕ} {w : ℝ} {m : Fin N → ℝ} (h : Generic k N w m)
    (z : Vac (1 : Matrix (Fin k) (Fin k) ℂ) (Matrix.J (Fin N) ℂ) w (Sum.elim m fun f => -m f))
    (hz : z.kappa2 .o = 0) : z.Nondegenerate := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : ∀ M N : Matrix (Fin 0) (Fin 0) ℂ, M = N := fun M N => by
      ext i; exact isEmptyElim i
    exact fun a b i _ _ _ _ _ _ => ⟨0, h0 _ _, h0 _ _, h0 _ _, h0 _ _, by
      ext i; exact isEmptyElim i⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hw := h.param_O (E := Fin k) (Fintype.card_fin k)
  have hF := forms_O k N m
  have hw0 := hw.pos
  have h8 := hw.eight
  obtain ⟨g', z', V, x, hV, hX, hF'⟩ := exists_diag z hF
  have hκ : z'.kappa2 .o = 0 := by rw [← hV.kappa2_eq]; exact hz
  refine hV.nondegenerate ?_
  rcases isEmpty_or_nonempty (Fin N ⊕ Fin N) with hΦ | ⟨⟨b₀⟩⟩
  · obtain ⟨n, hn, h1, T, hT⟩ := exists_iso_stdO hF' hX hκ hw
    refine hT.nondegenerate (nondegenerate_noStrings (hT.forms hF')
      (x := fun i : Fin n => chainX w (symX n w) i) rfl rfl h1 fun i j hij => ?_)
    rw [chainX, chainX] at hij
    have := eq_zero_of_irrational hw.irr (a := (i : ℤ) - j) (b := (j : ℤ) - i - 1)
      (by push_cast; linarith)
    omega
  · obtain ⟨i, a, hia⟩ := Vac.exists_string hF' hX hκ hw b₀
    have ha := (mass_pos_o hF' hX hκ hw rfl hia).ne'
    obtain ⟨n, hn, h1, h2, T, hT⟩ := Vac.exists_iso_string hF' hX hκ hw hia ha
    exact hT.nondegenerate
      (nondegenerate_string hn h1 h2 (hF.η_diag_of_ne ha) hw0 hw.irr (by linarith) hw.mass
        hw.injective (hw.two_mul_ne hF ha))

end

end Orientifold
end Counts
