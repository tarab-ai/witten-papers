import E8Hom.Rad
/-! ρ(g₀) is conjugate to the diagonal D by an exponential; hence the order-5 invariant can be read off D. -/
namespace E8Hom
attribute [local irreducible] cell look gens Dat.S Dat.U Dat.w Wt
noncomputable instance : Module ℚ E8 := inferInstanceAs (Module ℚ (Fin 248 → ℂ))
instance : IsScalarTower ℚ ℂ E8 := inferInstanceAs (IsScalarTower ℚ ℂ (Fin 248 → ℂ))
instance : SMulCommClass ℂ ℚ E8 := inferInstanceAs (SMulCommClass ℂ ℚ (Fin 248 → ℂ))
instance : SMulCommClass ℚ ℂ E8 := inferInstanceAs (SMulCommClass ℚ ℂ (Fin 248 → ℂ))
theorem qc (q : ℚ) (F : EndE) : q • F = (q:ℂ) • F := by
  ext t; show q • F t = (q:ℂ) • F t
  rw [← algebraMap_smul ℂ q (F t)]; rfl
noncomputable def ex (F : EndE) : EndE := IsNilpotent.exp F
theorem ex_semi {D F G : EndE} (hF : IsNilpotent F) (hG : IsNilpotent G) (h : D * F = G * D) : D * ex F = ex G * D := by
  obtain ⟨m, hm⟩ := hF; obtain ⟨n, hn⟩ := hG
  unfold ex
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_left m n) hm),
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_right m n) hn), Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : D * F^i = G^i * D := by
    have s : SemiconjBy D F G := h
    exact s.pow_right i
  rw [mul_smul_comm, this, smul_mul_assoc]
theorem ex_pres (u : E8) (h : IsNilpotent (B u)) : Pres (ex (B u)) := by
  -- exp(ad u)∘ad v = ad(exp(ad u) v)∘exp(ad u), through commuting left and right multiplications
  intro x y
  let D : LieDerivation ℂ E8 E8 :=
    { toLinearMap := B u
      leibniz' := fun a c => by
        show B u (B a c) = B a (B u c) - B c (B u a)
        rw [jacobi u a c, skew (B u a) c]; abel }
  have hD : D.toLinearMap = B u := rfl
  have hn : IsNilpotent D.toLinearMap := by rw [hD]; exact h
  have := (LieDerivation.exp D hn).map_lie x y
  rw [LieDerivation.exp_map_apply, LieDerivation.exp_map_apply, LieDerivation.exp_map_apply, hD] at this
  exact this
theorem pres_mul {F : EndE} (h : Pres F) (v : E8) : F * B v = B (F v) * F := by
  ext t; exact h v t
/-- Horner form of Σ cᵢ Aⁱ. -/
noncomputable def hor (A : EndE) : List ℤ → EndE
  | [] => 0
  | c::l => (c:ℂ) • 1 + hor A l * A
theorem adE_b (E : SV ℤ) (j : ℕ) : B (sZ E) (b j) = sZ (adE E j) := by
  unfold adE; rw [sem_br, s1, sZ_nil, add_zero]
theorem pwE_sem (E : SV ℤ) (n : ℕ) (v : SV ℤ) : sZ (pwE E n v) = (B (sZ E) ^ n) (sZ v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => unfold pwE; rw [ih, sZ_ap (B (sZ E)) (adE_b E), pow_succ]; rfl
theorem exE_sem (E : SV ℤ) (l : List ℤ) (v a : SV ℤ) : sZ (exE E l v a) = hor (B (sZ E)) l (sZ v) + sZ a := by
  induction l generalizing v a with
  | nil => unfold exE hor; simp
  | cons c l ih =>
    unfold exE hor; rw [ih, sZ_ap (B (sZ E)) (adE_b E), sZ_axpy]
    show hor _ l (B (sZ E) (sZ v)) + _ = ((c:ℂ) • sZ v + hor _ l (B (sZ E) (sZ v))) + _
    abel
theorem nil_of {E : SV ℤ} (h : upTo 248 (fun j => isZ (pwE E 12 [(j,1)])) = true) : B (sZ E) ^ 12 = 0 := by
  apply ext_b; intro j hj
  have := isZ_sem (upTo_spec h j hj); rw [pwE_sem, s1] at this; exact this
theorem hor_cs {A : EndE} (h : A^12 = 0) : hor A cs = (39916800:ℂ) • ex A := by
  unfold ex; rw [IsNilpotent.exp_eq_sum h]
  simp only [cs, hor, Finset.sum_range_succ, Finset.sum_range_zero, qc, add_mul, smul_mul_assoc, one_mul, zero_mul,
    Nat.factorial, zero_add, pow_zero]
  simp only [← pow_two, ← pow_succ, pow_one]
  push_cast; module
section
variable {d : Dat} (oe : d.OKE) (ok : d.OK) {α : ℂ} (rt : Rt α)
include oe
theorem comm12 : Commute (B (sZ d.E1)) (B (sZ d.E2)) := by
  have := isZ_sem oe.c12; rw [sem_br, sZ_nil, add_zero] at this
  have h := ad_lie (sZ d.E1) (sZ d.E2); rw [this, map_zero] at h
  exact (sub_eq_zero.mp h.symm)
theorem nilxy (x y : ℂ) : IsNilpotent (B (x • sZ d.E1 + y • sZ d.E2)) := by
  rw [map_add, map_smul, map_smul]
  have n1 : IsNilpotent (B (sZ d.E1)) := ⟨12, nil_of oe.n1⟩
  have n2 : IsNilpotent (B (sZ d.E2)) := ⟨12, nil_of oe.n2⟩
  exact (((comm12 oe).smul_left x).smul_right y).isNilpotent_add (n1.smul x) (n2.smul y)
theorem U_ex : mat d.U = ex (B (sZ d.E1 + sZ d.E2)) := by
  have e : sZ (axpy 1 d.E1 d.E2) = sZ d.E1 + sZ d.E2 := by rw [sZ_axpy]; simp
  have n := nil_of oe.n3
  rw [e] at n
  apply ext_b; intro j hj
  have := isZ_sem (upTo_spec oe.ex j hj)
  rw [sZ_axpy, exE_sem, s1, sZ_nil, add_zero, e, hor_cs n] at this
  rw [mat_b U_ge]
  have h : (39916800:ℂ) • (ex (B (sZ d.E1 + sZ d.E2)) (b j) - sZ (d.U j)) = 0 := by
    rw [← this]; push_cast; rw [LinearMap.smul_apply]; module
  exact (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (by norm_num))).symm
include ok rt
theorem straight : ∃ V W : EndE, Pres V ∧ Pres W ∧ W * V = 1 ∧ V * W = 1 ∧ gL d α * V = V * Dg d α := by
  have h10 := rt.h10
  have a0 : α ≠ 0 := by intro h; rw [h] at h10; norm_num at h10
  have q2 : α^2 ≠ 1 := fun h => absurd (a5 rt 1 (by simpa using h)) (by norm_num)
  have q6 : α^6 ≠ 1 := fun h => absurd (a5 rt 3 (by simpa using h)) (by norm_num)
  -- x with 1 + x = x α⁻²
  obtain ⟨x, hx⟩ : ∃ x : ℂ, (1 + x) * α^2 = x := ⟨α^2/(1-α^2), by have := sub_ne_zero.mpr q2.symm; field_simp; ring⟩
  obtain ⟨y, hy⟩ : ∃ y : ℂ, (1 + y) * α^6 = y := ⟨α^6/(1-α^6), by have := sub_ne_zero.mpr q6.symm; field_simp; ring⟩
  let u := x • sZ d.E1 + y • sZ d.E2
  have nu : IsNilpotent (B u) := nilxy oe x y
  have neg : B (-u) = - B u := map_neg _ _
  have nn : IsNilpotent (B (-u)) := by rw [neg]; exact nu.neg
  have nU : IsNilpotent (B (sZ d.E1 + sZ d.E2)) := by simpa using nilxy oe 1 1
  refine ⟨ex (B u), ex (B (-u)), ex_pres _ nu, ex_pres _ nn, ?_, ?_, ?_⟩
  · rw [neg]; exact IsNilpotent.exp_neg_mul_exp_self nu
  · rw [neg]; exact IsNilpotent.exp_mul_exp_neg_self nu
  have c : Commute (B (sZ d.E1 + sZ d.E2)) (B u) := by
    have k := comm12 oe
    show Commute (B (sZ d.E1 + sZ d.E2)) (B (x • sZ d.E1 + y • sZ d.E2))
    rw [map_add, map_add, map_smul, map_smul]
    exact (((Commute.refl _).add_left k.symm).smul_right x).add_right ((k.add_left (Commute.refl _)).smul_right y)
  have s : mat d.U * ex (B u) = ex (B ((1+x) • sZ d.E1 + (1+y) • sZ d.E2)) := by
    have : (1+x) • sZ d.E1 + (1+y) • sZ d.E2 = (sZ d.E1 + sZ d.E2) + u := by
      show _ = _ + (x • sZ d.E1 + y • sZ d.E2); module
    rw [U_ex oe, this, map_add B (sZ d.E1 + sZ d.E2) u]; exact (IsNilpotent.exp_add_of_commute c nU nu).symm
  have w (l : SV ℤ) (m : ℕ) (hm : (l.all fun p => Nat.beq m (d.w p.1)) = true) (hl : m < 10) :
      Dg d α (sZ l) = α^m • sZ l :=
    Dg_sZ h10 m l fun p hp => by rw [Nat.mod_eq_of_lt hl]; exact Nat.eq_of_beq_eq_true (allB hm p hp)
  show Dg d α * mat d.U * ex (B u) = _
  rw [mul_assoc, s]
  have key : Dg d α * B ((1+x) • sZ d.E1 + (1+y) • sZ d.E2) = B u * Dg d α := by
    have e : Dg d α ((1+x) • sZ d.E1 + (1+y) • sZ d.E2) = u := by
      rw [map_add, map_smul, map_smul, w _ 2 oe.w1 (by norm_num), w _ 6 oe.w2 (by norm_num), smul_smul,
        smul_smul, hx, hy]
    rw [pres_mul (Dg_pres ok h10), e]
  exact ex_semi (nilxy oe (1+x) (1+y)) nu key
theorem RP_iff (C : ℂ) : RP C (gL d α * gL d α) ↔ RP C (Dg d α * Dg d α) := by
  obtain ⟨V, W, hV, hW, h1, h2, e⟩ := straight oe ok rt
  have e2 : V * (Dg d α * Dg d α) = (gL d α * gL d α) * V := by
    rw [mul_assoc (gL d α), e, ← mul_assoc (gL d α), e, mul_assoc]
  refine ⟨RP_conj hW h2 h1 ?_, RP_conj hV h1 h2 e2⟩
  calc W * (gL d α * gL d α) = W * ((gL d α * gL d α) * V) * W := by rw [mul_assoc, mul_assoc _ V W, h2, mul_one]
    _ = W * V * (Dg d α * Dg d α) * W := by rw [← e2]; simp only [mul_assoc]
    _ = _ := by rw [h1, one_mul]
end
section
variable (kWg : allL gens cWg = true) (kWo : upTo 248 cWo = true) {d : Dat} {α : ℂ} (rt : Rt α)
  {C C' : ZA} {r : ℕ} {NI : List (List ZA)} {dd : ℕ} (on : d.OKN C r C' NI dd)
include rt in
theorem DD_fix {j : ℕ} (h : Nat.beq (d.w j % 5) 0 = true) : (Dg d α * Dg d α) (b j) = b j := by
  have := Nat.eq_of_beq_eq_true h
  have e : 2 * d.w j = 10 * (d.w j / 5) := by omega
  rw [DD_b, e, pow_mul, rt.h10, one_pow, one_smul]
theorem b_ne {j : ℕ} (h : j < 248) : b j ≠ 0 := fun e => by
  have e1 : b j ⟨j, h⟩ = 1 := ite_eq_left rfl
  rw [e] at e1; exact zero_ne_one e1
include kWg kWo rt on
theorem RP_pos : RP (fA α C) (Dg d α * Dg d α) := by
  have hr := on.hr; rw [Bool.and_eq_true] at hr
  have hr0 : r < 240 := Nat.le_of_ble_eq_true hr.1
  refine ⟨b r, b_ne (by omega), DD_fix rt hr.2, fun v _ => ?_⟩
  rw [← sub_eq_zero]
  show Q d α (fA α C) (b r) v = 0
  rw [E8_apply_sum v (Q d α (fA α C) (b r))]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h0 : Wt r + Wt i.val = 0
  · have k := upTo_spec (upTo_spec kWo r (by omega)) i.val i.isLt
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at k
    rcases k with (k | ⟨_, k⟩) | ⟨k, _⟩
    · exact absurd h0 k
    · rw [Nat.eq_of_beq_eq_true k, Q_val rt, eqZ_eq on.p]; simp [fA, z0]
    · have := Nat.le_of_ble_eq_true k; omega
  · rw [Q_zero kWg _ h0, mul_zero]
theorem RP_neg : ¬ RP (fA α C') (Dg d α * Dg d α) := by
  rintro ⟨u, u0, hu, H⟩
  have HQ : ∀ v, (Dg d α * Dg d α) v = v → Q d α (fA α C') u v = 0 := fun v hv => sub_eq_zero.mpr (H v hv)
  have low : ∀ i : Fin 248, i.val < 240 → u i = 0 := by
    intro i hi
    have k := upTo_spec on.n i.val hi
    unfold Dat.cneg at k
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at k
    obtain ⟨o1, o2⟩ := opp_facts hi
    rcases k with k | ⟨k1, k2⟩
    · have f := fix_coord hu i
      have ne : α^(2*d.w i.val) ≠ 1 := fun e => by
        rw [a5 rt _ e] at k; exact absurd k (by decide)
      have : (α^(2*d.w i.val) - 1) * u i = 0 := by linear_combination f
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ne)
    · have q := HQ _ (DD_fix rt k1)
      rw [Q_opp kWg kWo _ u hi (by omega) o2 o1, Q_val rt] at q
      exact (mul_eq_zero.mp q).resolve_right (nz rt k2)
  have M : ∀ k < 8, ∑ a : Fin 8, u (Fin.natAdd 240 a) * fA α (d.qv C' (240+a.val) (240+k)) = 0 := by
    intro k hk
    have q := HQ (b (240+k)) (DD_fix rt (by rw [Nat.eq_of_beq_eq_true (upTo_spec on.h0 k hk)]; rfl))
    have e := E8_apply_sum u ((Q d α (fA α C')).flip (b (240+k)))
    rw [LinearMap.flip_apply, q] at e
    have e := e.trans (Fin.sum_univ_add (a := 240) (b := 8) _)
    rw [Finset.sum_eq_zero (fun i _ => by rw [low _ (by simp), zero_mul]), zero_add] at e
    rw [e]; exact Finset.sum_congr rfl fun a _ => by rw [LinearMap.flip_apply, ← Q_val rt]; rfl
  have sumS : ∀ n (f : ℕ → ZA), fA α (Dat.sumZA n f) = ∑ k ∈ Finset.range n, fA α (f k) := by
    intro n f; induction n with
    | zero => simp [Dat.sumZA, fA, z0]
    | succ n ih => rw [Finset.sum_range_succ, ← ih, ← fA_add]; rfl
  have high : ∀ c : Fin 8, u (Fin.natAdd 240 c) = 0 := by
    intro c
    have key : ∑ a : Fin 8, u (Fin.natAdd 240 a) * fA α (if a.val = c.val then ⟨dd,0,0,0⟩ else z0) = 0 := by
      calc _ = ∑ a : Fin 8, u (Fin.natAdd 240 a) * ∑ k ∈ Finset.range 8,
            fA α (d.qv C' (240+a.val) (240+k)) * fA α (Dat.ent NI k c.val) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← eqZ_eq (upTo_spec (upTo_spec on.inv a.val a.isLt) c.val c.isLt), sumS]
            congr 1; exact Finset.sum_congr rfl fun k _ => fA_mul rt _ _
        _ = ∑ k ∈ Finset.range 8, (∑ a : Fin 8, u (Fin.natAdd 240 a) * fA α (d.qv C' (240+a.val) (240+k)))
              * fA α (Dat.ent NI k c.val) := by
            simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => (mul_assoc _ _ _).symm
        _ = 0 := Finset.sum_eq_zero fun k hk => by rw [M k (Finset.mem_range.mp hk), zero_mul]
    rw [Finset.sum_eq_single c] at key
    · rw [ite_eq_left rfl] at key
      have : fA α ⟨dd,0,0,0⟩ = dd := by simp [fA]
      rw [this] at key
      exact (mul_eq_zero.mp key).resolve_right (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.le_of_ble_eq_true on.hdd)))
    · intro a _ ha; rw [ite_eq_right (fun e => ha (Fin.ext e))]; simp [fA, z0]
    · intro h; exact absurd (Finset.mem_univ _) h
  apply u0; funext i
  by_cases hi : i.val < 240
  · exact low i hi
  · have := high ⟨i.val - 240, by omega⟩
    have e : Fin.natAdd 240 (⟨i.val - 240, by omega⟩ : Fin 8) = i := Fin.ext (by simp; omega)
    rw [e] at this; exact this
end
end E8Hom
