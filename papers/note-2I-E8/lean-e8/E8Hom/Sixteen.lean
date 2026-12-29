import E8Hom.Exp
import E8Hom.D0
import E8Hom.D1
import E8Hom.D2
import E8Hom.D3
import E8Hom.D4
import E8Hom.D5
import E8Hom.D6
import E8Hom.D7
import E8Hom.D8
/-! The sixteen homomorphisms and their pairwise non-conjugacy, from the finite checks. -/
namespace E8Hom
/-- Two homomorphisms Γ → Aut(𝔢₈) are conjugate. -/
def IsConjHom (ρ ρ' : Γ →* AutE8) : Prop := ∃ φ : AutE8, ∀ x, φ * ρ x * φ⁻¹ = ρ' x
def D9 (q : ℕ) : Dat := match q with
  | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3 | 4 => d4 | 5 => d5 | 6 => d6 | 7 => d7 | _ => d8
/-- Data set of the i-th map: 0,0,1,1,…,6,6,7,8. -/
def ix (i : Fin 16) : ℕ := if i.val < 14 then i.val / 2 else i.val - 7
/-- Is the second root (outer twist) used? -/
def tw (i : Fin 16) : Bool := decide (i.val < 14) && Nat.beq (i.val % 2) 1
def tv (i : Fin 16) : ZA :=
  let d := D9 (ix i); bif tw i then ⟨d.p-d.q,0,-d.q,d.q⟩ else ⟨d.p,0,d.q,-d.q⟩
def zsub (x y : ZA) : ZA := ⟨x.x0-y.x0, x.x1-y.x1, x.x2-y.x2, x.x3-y.x3⟩
/-- Trace and index separate all pairs but the two twist pairs of data sets 1 and 6. -/
theorem tab_sep : ∀ i j : Fin 16, i ≠ j → Dat.nzv (zsub (tv i) (tv j)) = true ∨ (D9 (ix i)).hh ≠ (D9 (ix j)).hh ∨
    (i.val, j.val) ∈ [(2,3),(3,2),(12,13),(13,12)] := by decide +kernel
theorem Rt.tw {α : ℂ} (rt : Rt α) : Rt (α^3) where
  h5 := by linear_combination (α^10 - α^5 + 1) * rt.h5
  h4 := by linear_combination (α^7 - α^4 - α^2 + α) * rt.h5 + rt.h4

theorem conj_trace {ρ ρ' : Γ →* AutE8} (h : IsConjHom ρ ρ') (x : Γ) :
    LinearMap.trace ℂ E8 (rp ρ x) = LinearMap.trace ℂ E8 (rp ρ' x) := by
  obtain ⟨φ, h⟩ := h
  have e : rp ρ' x = (φ.1 : E8 →ₗ[ℂ] E8) * rp ρ x * ((φ⁻¹).1 : E8 →ₗ[ℂ] E8) := by
    show ((ρ' x).1 : E8 →ₗ[ℂ] E8) = _; rw [← h x]; rfl
  have i1 : ((φ⁻¹).1 : E8 →ₗ[ℂ] E8) * (φ.1 : E8 →ₗ[ℂ] E8) = 1 := by
    ext t; exact φ.1.symm_apply_apply t
  rw [e, tr_conj i1]
theorem conj_RP {ρ ρ' : Γ →* AutE8} (h : IsConjHom ρ ρ') (x : Γ) {C : ℂ} (r : RP C (rp ρ x * rp ρ x)) :
    RP C (rp ρ' x * rp ρ' x) := by
  obtain ⟨φ, h⟩ := h
  have i1 : ((φ⁻¹).1 : E8 →ₗ[ℂ] E8) * (φ.1 : E8 →ₗ[ℂ] E8) = 1 := by
    ext t; exact φ.1.symm_apply_apply t
  have i2 : (φ.1 : E8 →ₗ[ℂ] E8) * ((φ⁻¹).1 : E8 →ₗ[ℂ] E8) = 1 := by
    ext t; exact φ.1.apply_symm_apply t
  have e : (φ.1 : E8 →ₗ[ℂ] E8) * rp ρ x = rp ρ' x * (φ.1 : E8 →ₗ[ℂ] E8) := by
    have : φ * ρ x = ρ' x * φ := by rw [← h x]; group
    exact congrArg (fun a : AutE8 => (a.1 : E8 →ₗ[ℂ] E8)) this
  refine RP_conj (φ := (φ.1 : E8 →ₗ[ℂ] E8)) (fun u v => φ.2 u v) i1 i2 ?_ r
  rw [← mul_assoc, e, mul_assoc, e, mul_assoc]
theorem conj_symm {ρ ρ' : Γ →* AutE8} (h : IsConjHom ρ ρ') : IsConjHom ρ' ρ := by
  obtain ⟨φ, h⟩ := h
  exact ⟨φ⁻¹, fun x => by rw [← h x]; group⟩
/-- The index of the fixed algebra is a conjugation invariant. -/
theorem conj_index {ρ ρ' : Γ →* AutE8} (hc : IsConjHom ρ ρ') (dim : Module.finrank ℂ (fixed ρ') = 3)
    {h e f h' e' f' : E8} (t : IsSl2Triple h e f) (t' : IsSl2Triple h' e' f') (hh : h ∈ fixed ρ) (he : e ∈ fixed ρ)
    (hh' : h' ∈ fixed ρ') (he' : e' ∈ fixed ρ') (hf' : f' ∈ fixed ρ') : kap h h = kap h' h' := by
  obtain ⟨φ, hc⟩ := hc
  let F : E8 →ₗ[ℂ] E8 := φ.1
  have i1 : ((φ⁻¹).1 : E8 →ₗ[ℂ] E8) * F = 1 := by ext t; exact φ.1.symm_apply_apply t
  have i2 : F * ((φ⁻¹).1 : E8 →ₗ[ℂ] E8) = 1 := by ext t; exact φ.1.apply_symm_apply t
  have pF : Pres F := fun u v => φ.2 u v
  have mv : ∀ v ∈ fixed ρ, F v ∈ fixed ρ' := by
    intro v hv x
    have : ρ' x * φ = φ * ρ x := by rw [← hc x]; group
    have := congrArg (fun a : AutE8 => a.1 v) this
    exact this.trans (congrArg (fun y => φ.1 y) (hv x))
  have T : IsSl2Triple (F h) (F e) (F f) := by
    refine ⟨fun h0 => t.h_ne_zero ?_, ?_, ?_, ?_⟩
    · have := LinearMap.congr_fun i1 h
      rw [← show _ = h from this]; show ((φ⁻¹).1 : E8 →ₗ[ℂ] E8) (F h) = 0; rw [h0, map_zero]
    · show B (F e) (F f) = F h; rw [← pF]; exact congrArg F t.lie_e_f
    · show B (F h) (F e) = _; rw [← pF, ← map_nsmul]; exact congrArg F t.lie_h_e_nsmul
    · show B (F h) (F f) = _; rw [← pF, ← map_nsmul, ← map_neg]; exact congrArg F t.lie_h_f_nsmul
  rw [← kap_conj pF i1 i2 h h]
  exact idx dim t' T hh' he' hf' (mv h hh) (mv e he)

theorem sixteen_of (ok : ∀ q < 9, (D9 q).OK) (oe1 : d1.OKE) (oe6 : d6.OKE) (on1 : d1.OKN cp1 rr1 cm1 ni1 dd1)
    (on6 : d6.OKN cp6 rr6 cm6 ni6 dd6) (kWg : allL gens cWg = true) (kWo : upTo 248 cWo = true) :
    ∃ ρ : Fin 16 → (Γ →* AutE8),
      (∀ i, Module.finrank ℂ (fixed (ρ i)) = 3 ∧ ∃ h e f : E8, h ∈ fixed (ρ i) ∧ e ∈ fixed (ρ i) ∧ f ∈ fixed (ρ i) ∧
        IsSl2Triple h e f) ∧
      ∀ i j, i ≠ j → ¬ IsConjHom (ρ i) (ρ j) := by
  obtain ⟨α, rt⟩ := root
  let β (i : Fin 16) : ℂ := bif tw i then α^3 else α
  have rb (i : Fin 16) : Rt (β i) := by
    show Rt (bif tw i then α^3 else α); cases tw i
    · exact rt
    · exact rt.tw
  have okk (i : Fin 16) : (D9 (ix i)).OK := ok _ (by unfold ix; split_ifs <;> omega)
  choose ρ hs hg using fun i => hom_exists (okk i) (rb i)
  have dim (i) : Module.finrank ℂ (fixed (ρ i)) = 3 := fix_dim (okk i) (rb i) (hs i) (hg i)
  have trip (i) := triple (okk i) (rb i) (hs i) (hg i)
  have tr1 (i) : LinearMap.trace ℂ E8 (rp (ρ i) g₀) = fA α (tv i) := by
    rw [trace_g (okk i) (rb i) (hs i) (hg i)]
    show _ + _ * ((bif tw i then α^3 else α)^2 - (bif tw i then α^3 else α)^3) = _
    unfold tv fA; cases tw i
    · simp only [cond_false]; push_cast; ring
    · simp only [cond_true]; push_cast
      linear_combination ((D9 (ix i)).q : ℂ) * (rt.h4 + (α - α^4) * rt.h5)
  refine ⟨ρ, fun i => ⟨dim i, ?_⟩, ?_⟩
  · obtain ⟨h, e, f, a, b', c, t, _⟩ := trip i; exact ⟨h, e, f, a, b', c, t⟩
  -- the two hard pairs
  have hard : ∀ (d : Dat) (C C' : ZA) (r : ℕ) (NI : List (List ZA)) (dd : ℕ), d.OK → d.OKE → d.OKN C r C' NI dd →
      fA (α^3) C' = fA α C → ∀ i j : Fin 16, D9 (ix i) = d → D9 (ix j) = d → β i = α → β j = α^3 →
      ¬ IsConjHom (ρ i) (ρ j) := by
    intro d C C' r NI dd o oe on hC i j ei ej bi bj hc
    have p : RP (fA α C) (gL d α * gL d α) := (RP_iff oe o rt _).mpr (RP_pos kWg kWo rt on)
    have n : ¬ RP (fA (α^3) C') (gL d (α^3) * gL d (α^3)) :=
      fun h => RP_neg kWg kWo rt.tw on ((RP_iff oe o rt.tw _).mp h)
    have gi : rp (ρ i) g₀ = gL d α := by have := hg i; rw [ei, bi] at this; exact this
    have gj : rp (ρ j) g₀ = gL d (α^3) := by have := hg j; rw [ej, bj] at this; exact this
    have q := conj_RP hc g₀ (by rw [gi]; exact p)
    rw [gj, ← hC] at q; exact n q
  have c1 : fA (α^3) cm1 = fA α cp1 := by
    simp only [fA, cm1, cp1]; push_cast
    linear_combination (-14:ℂ) * (rt.h4 + (α - α^4) * rt.h5)
  have c6 : fA (α^3) cm6 = fA α cp6 := by
    simp only [fA, cm6, cp6]; push_cast
    linear_combination (14:ℂ) * (rt.h4 + (α - α^4) * rt.h5)
  have H1 := hard d1 _ _ _ _ _ (ok 1 (by norm_num)) oe1 on1 c1 2 3 rfl rfl rfl rfl
  have H6 := hard d6 _ _ _ _ _ (ok 6 (by norm_num)) oe6 on6 c6 12 13 rfl rfl rfl rfl
  intro i j hij hc
  rcases tab_sep i j hij with h | h | h
  · apply nz rt h
    have := conj_trace hc g₀; rw [tr1, tr1] at this
    have e : fA α (zsub (tv i) (tv j)) = fA α (tv i) - fA α (tv j) := by unfold fA zsub; push_cast; ring
    rw [e, this, sub_self]
  · obtain ⟨h1, e1, f1, a1, b1, _, t1, k1⟩ := trip i
    obtain ⟨h2, e2, f2, a2, b2, c2, t2, k2⟩ := trip j
    have := conj_index hc (dim j) t1 t2 a1 b1 a2 b2 c2
    rw [k1, k2] at this; exact h (by exact_mod_cast this)
  · have fin (a : Fin 16) (n : ℕ) (hn : n < 16) (h : a.val = n) : a = ⟨n, hn⟩ := Fin.ext h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [fin i 2 (by norm_num) h, fin j 3 (by norm_num) h'] at hc; exact H1 hc
    · rw [fin i 3 (by norm_num) h, fin j 2 (by norm_num) h'] at hc; exact H1 (conj_symm hc)
    · rw [fin i 12 (by norm_num) h, fin j 13 (by norm_num) h'] at hc; exact H6 hc
    · rw [fin i 13 (by norm_num) h, fin j 12 (by norm_num) h'] at hc; exact H6 (conj_symm hc)
end E8Hom
