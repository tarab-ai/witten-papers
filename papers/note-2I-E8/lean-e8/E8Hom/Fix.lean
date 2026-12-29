import E8Hom.Hom
/-! The fixed algebra: dimension 3 (character count), an explicit 𝔰𝔩₂-triple, and the index invariant. -/
namespace E8Hom
open Matrix
noncomputable instance : Module.Finite ℂ E8 := inferInstanceAs (Module.Finite ℂ (Fin 248 → ℂ))
instance : Module.Free ℂ E8 := inferInstanceAs (Module.Free ℂ (Fin 248 → ℂ))
/-- Class representatives of SL(2,5). -/
def cr : Fin 9 → Γ := ![1, s₀*s₀, g₀*g₀, g₀*(g₀*(g₀*g₀)), g₀, g₀*(g₀*g₀), s₀, s₀*g₀, s₀*(g₀*(s₀*g₀))]
def cn : Fin 9 → ℕ := ![1, 1, 12, 12, 12, 12, 30, 20, 20]
/-- The class of an element, from its trace and off-diagonal entries. -/
def cl (x : Γ) : Fin 9 :=
  let t := x.1 0 0 + x.1 1 1
  let c := if x.1 0 1 = 0 then x.1 1 0 else x.1 0 1
  if t = 0 then 6 else if t = 1 then 7 else if t = 4 then 8
  else if t = 2 then (if c = 0 then 0 else if c = 1 ∨ c = 4 then 3 else 2)
  else (if c = 0 then 1 else if c = 1 ∨ c = 4 then 4 else 5)
theorem cl_spec : ∀ x : Γ, ∃ y : Γ, y * x = cr (cl x) * y := by decide +kernel
theorem cl_card : ∀ i : Fin 9, (Finset.univ.filter fun x : Γ => cl x = i).card = cn i := by decide +kernel
theorem card_Γ : Nat.card Γ = 120 := by rw [Nat.card_eq_fintype_card]; decide +kernel

theorem gen_Γ (Q : Submonoid Γ) (qs : s₀ ∈ Q) (qg : g₀ ∈ Q) (x : Γ) : x ∈ Q := by
  obtain ⟨p, rfl⟩ := nf₀_bij.2 x
  have k (n : ℕ) := Q.pow_mem qg n
  have m : s₀*g₀^2*s₀ ∈ Q := Q.mul_mem (Q.mul_mem qs (k 2)) qs
  refine Q.mul_mem ?_ (k _)
  generalize p.1 = i
  fin_cases i
  exacts [Q.one_mem, qs, Q.mul_mem qg qs, Q.mul_mem (k 2) qs, Q.mul_mem (k 3) qs, Q.mul_mem (k 4) qs, m,
    Q.mul_mem qg m, Q.mul_mem (k 2) m, Q.mul_mem (k 3) m, Q.mul_mem (k 4) m,
    Q.mul_mem (Q.mul_mem (Q.mul_mem (Q.mul_mem qs (k 3)) qs) (k 2)) qs]

/-- The underlying linear representation. -/
noncomputable def rp (ρ : Γ →* AutE8) : Representation ℂ Γ E8 where
  toFun x := ((ρ x).1 : E8 →ₗ[ℂ] E8)
  map_one' := by rw [map_one]; rfl
  map_mul' x y := by rw [map_mul]; rfl
/-- The vectors fixed by Γ: the Lie algebra of the centraliser. -/
def fixed (ρ : Γ →* AutE8) : LieSubalgebra ℂ E8 where
  carrier := {v | ∀ x, (ρ x).1 v = v}
  zero_mem' := fun x => map_zero _
  add_mem' := fun {u v} hu hv x => by rw [map_add, hu, hv]
  smul_mem' := fun c u hu x => by rw [map_smul, hu]
  lie_mem' := fun {u v} hu hv x => by
    have := (ρ x).2 u v; rw [show (ρ x).1 ⁅u, v⁆ = _ from this, hu, hv]

section
variable {d : Dat} (ok : d.OK) {α : ℂ} (rt : Rt α) {ρ : Γ →* AutE8}
  (hs : ((ρ s₀).1 : E8 →ₗ[ℂ] E8) = sL d α) (hg : ((ρ g₀).1 : E8 →ₗ[ℂ] E8) = gL d α)
include ok rt hs hg
theorem trace_g : LinearMap.trace ℂ E8 (rp ρ g₀) = d.p + d.q * (α^2 - α^3) := by
  have e : rp ρ g₀ = gL d α := hg
  have t : LinearMap.trace ℂ E8 (gL d α) = fA α d.T1 := trace_sem (gL_b ok rt)
  rw [e, t, eqZ_eq ok.t1]; simp only [fA]; push_cast; ring
theorem fix_dim : Module.finrank ℂ (fixed ρ) = 3 := by
  have es : rp ρ s₀ = sL d α := hs
  have eg : rp ρ g₀ = gL d α := hg
  let τ : Γ → ℂ := fun x => LinearMap.trace ℂ E8 (rp ρ x)
  have hc (x : Γ) : τ x = τ (cr (cl x)) := by
    obtain ⟨y, hy⟩ := cl_spec x
    have : cr (cl x) = y * x * y⁻¹ := by rw [hy]; group
    show LinearMap.trace ℂ E8 (rp ρ x) = LinearMap.trace ℂ E8 (rp ρ (cr (cl x)))
    rw [this, map_mul, LinearMap.trace_mul_comm, ← map_mul]; congr 2; group
  have hsum : ∑ x : Γ, τ x = ∑ i : Fin 9, (cn i : ℂ) * τ (cr i) := by
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := cl)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => τ (cr i)) (fun x hx => by rw [hc x, (Finset.mem_filter.mp hx).2]),
      Finset.sum_const, cl_card, nsmul_eq_mul]
  have S1 (k : ℕ) := sL_b ok rt k
  have G1 (k : ℕ) := gL_b ok rt k
  have t0 : τ (cr 0) = 248 := by
    show LinearMap.trace ℂ E8 (rp ρ 1) = 248
    rw [map_one, LinearMap.trace_one]
    have : Module.finrank ℂ E8 = 248 := by
      show Module.finrank ℂ (Fin 248 → ℂ) = 248; simp
    rw [this]; norm_num
  have t1 : τ (cr 1) = fA α d.T5 := by
    show LinearMap.trace ℂ E8 (rp ρ (s₀*s₀)) = _
    rw [map_mul (rp ρ), es]; exact trace_sem fun k => by rw [s_ap ok rt, ← S1]; rfl
  have t2 : τ (cr 2) = fA α d.T2 := by
    show LinearMap.trace ℂ E8 (rp ρ (g₀*g₀)) = _
    rw [map_mul (rp ρ), eg]; exact trace_sem fun k => by rw [g_ap ok rt, ← G1]; rfl
  have t3 : τ (cr 3) = fA α d.T4 := by
    show LinearMap.trace ℂ E8 (rp ρ (g₀*(g₀*(g₀*g₀)))) = _
    rw [map_mul (rp ρ), map_mul (rp ρ), map_mul (rp ρ), eg]
    exact trace_sem fun k => by rw [g_ap ok rt, g_ap ok rt, g_ap ok rt, ← G1]; rfl
  have t4 : τ (cr 4) = fA α d.T1 := by
    show LinearMap.trace ℂ E8 (rp ρ g₀) = _
    rw [eg]; exact trace_sem G1
  have t5 : τ (cr 5) = fA α d.T3 := by
    show LinearMap.trace ℂ E8 (rp ρ (g₀*(g₀*g₀))) = _
    rw [map_mul (rp ρ), map_mul (rp ρ), eg]; exact trace_sem fun k => by rw [g_ap ok rt, g_ap ok rt, ← G1]; rfl
  have t6 : τ (cr 6) = fA α d.T6 := by
    show LinearMap.trace ℂ E8 (rp ρ s₀) = _
    rw [es]; exact trace_sem S1
  have t7 : τ (cr 7) = fA α d.T7 := by
    show LinearMap.trace ℂ E8 (rp ρ (s₀*g₀)) = _
    rw [map_mul (rp ρ), es, eg]; exact trace_sem fun k => by rw [s_ap ok rt, ← G1]; rfl
  have t8 : τ (cr 8) = fA α d.T8 := by
    show LinearMap.trace ℂ E8 (rp ρ (s₀*(g₀*(s₀*g₀)))) = _
    rw [map_mul (rp ρ), map_mul (rp ρ), map_mul (rp ρ), es, eg]
    exact trace_sem fun k => by rw [s_ap ok rt, g_ap ok rt, s_ap ok rt, ← G1]; rfl
  have tt := congrArg (fA α) (eqZ_eq ok.tt)
  simp only [fA_add, fA_mul rt] at tt
  have c1 : fA α ⟨248,0,0,0⟩ = 248 := by simp [fA]
  have c2 : fA α ⟨360,0,0,0⟩ = 360 := by simp [fA]
  have c3 : fA α Dat.n30 = 30 := by simp [fA, Dat.n30]
  have c4 : fA α Dat.n20 = 20 := by simp [fA, Dat.n20]
  have c5 : fA α Dat.n12 = 12 := by simp [fA, Dat.n12]
  rw [c1, c2, c3, c4, c5] at tt
  have tot : ∑ x : Γ, τ x = 360 := by
    rw [hsum, Fin.sum_univ_succ, Fin.sum_univ_eight]
    show (cn 0 : ℂ) * τ (cr 0) + ((cn 1 : ℂ) * τ (cr 1) + (cn 2 : ℂ) * τ (cr 2) + (cn 3 : ℂ) * τ (cr 3)
      + (cn 4 : ℂ) * τ (cr 4) + (cn 5 : ℂ) * τ (cr 5) + (cn 6 : ℂ) * τ (cr 6) + (cn 7 : ℂ) * τ (cr 7)
      + (cn 8 : ℂ) * τ (cr 8)) = 360
    rw [t0, t1, t2, t3, t4, t5, t6, t7, t8]
    simp only [cn]; norm_num [Matrix.cons_val]; linear_combination tt
  haveI : Invertible (Nat.card Γ : ℂ) := invertibleOfNonzero (by rw [card_Γ]; norm_num)
  have m := Representation.card_inv_mul_sum_char_eq_finrank (rp ρ)
  have m' : ((120:ℕ):ℂ)⁻¹ * ∑ x : Γ, τ x = Module.finrank ℂ (Representation.invariants (rp ρ)) := by
    rw [← card_Γ]; exact m
  rw [tot] at m'
  have : (Module.finrank ℂ (Representation.invariants (rp ρ)) : ℂ) = (3:ℕ) := by rw [← m']; norm_num
  have := Nat.cast_injective this
  exact this
omit rt hs hg ok in
theorem cellA_sem (i j : ℕ) : sem (fA α) (cellA i j) = B (b i) (b j) := by
  rw [B_b]; unfold cellA
  induction cell i j with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons, sem_cons, ih, sZ_cons]; congr 2; simp [fA]
omit hs hg ok in
theorem adA_sem (l m : SV ZA) : sem (fA α) (adA l m) = B (sem (fA α) l) (sem (fA α) m) := by
  have := sem_bind (fA_add α) (fA_mul rt) (B.flip (sem (fA α) m)) (f := fun i => ap (cellA i) m) (fun k => by
    rw [LinearMap.flip_apply]
    exact (sem_ap (fA_add α) (fA_mul rt) (B (b k)) (fun j => (cellA_sem k j).symm) m).symm) l []
  rw [sem_nil, add_zero] at this; exact this
omit hs hg ok in
theorem scA_sem (c : ℤ) (l : SV ZA) : sem (fA α) (scA c l) = (c:ℂ) • sem (fA α) l := by
  unfold scA; rw [sem_axpy (fA_add α) (fA_mul rt)]; simp [fA]
theorem fixed_of (v : SV ZA) (h1 : eqA (ap d.sf v) v = true) (h2 : eqA (ap d.gf v) v = true) :
    sem (fA α) v ∈ fixed ρ := by
  have a1 := eqA_sem rt h1; rw [s_ap ok rt] at a1
  have a2 := eqA_sem rt h2; rw [g_ap ok rt] at a2
  let Q : Submonoid Γ :=
    { carrier := {x | (ρ x).1 (sem (fA α) v) = sem (fA α) v}
      one_mem' := by show (ρ 1).1 _ = _; rw [map_one]; rfl
      mul_mem' := fun {x y} hx hy => by
        have hx : (ρ x).1 (sem (fA α) v) = sem (fA α) v := hx
        have hy : (ρ y).1 (sem (fA α) v) = sem (fA α) v := hy
        show (ρ (x*y)).1 _ = _; rw [map_mul]; show (ρ x).1 ((ρ y).1 _) = _; rw [hy, hx] }
  exact fun x => gen_Γ Q ((LinearMap.congr_fun hs _).trans a1) ((LinearMap.congr_fun hg _).trans a2) x
/-- The trace form. -/
noncomputable def kap (u v : E8) : ℂ := LinearMap.trace ℂ E8 (B u * B v)
theorem triple : ∃ h e f : E8, h ∈ fixed ρ ∧ e ∈ fixed ρ ∧ f ∈ fixed ρ ∧ IsSl2Triple h e f ∧ kap h h = d.hh := by
  have fx := ok.fix
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true] at fx
  obtain ⟨⟨h1, h2⟩, ⟨e1', e2⟩, ⟨f1, f2⟩⟩ := fx
  have tr := ok.tri; simp only [Bool.and_eq_true] at tr
  obtain ⟨⟨b1, b2⟩, b3⟩ := tr
  have b1 := eqA_sem rt b1; have b2 := eqA_sem rt b2; have b3 := eqA_sem rt b3
  rw [adA_sem rt, scA_sem rt] at b1 b2 b3
  have nn := ok.N; rw [Bool.and_eq_true] at nn
  have N0 : 0 < d.N := Nat.le_of_ble_eq_true nn.1
  have H0 : 0 < d.hh := Nat.le_of_ble_eq_true nn.2
  have N1 : (d.N : ℂ) ≠ 0 := by exact_mod_cast N0.ne'
  have kk : kap (sem (fA α) d.h) (sem (fA α) d.h) = d.hh := by
    unfold kap
    rw [trace_sem (α := α) (f := fun k => adA d.h (adA d.h (e1 k))) (fun k => by
      rw [adA_sem rt, adA_sem rt, e1_sem]; rfl), eqZ_eq ok.hh]
    simp [fA]
  refine ⟨sem (fA α) d.h, sem (fA α) d.e, (d.N:ℂ)⁻¹ • sem (fA α) d.f, fixed_of ok rt hs hg _ h1 h2,
    fixed_of ok rt hs hg _ e1' e2, (fixed ρ).smul_mem _ (fixed_of ok rt hs hg _ f1 f2), ⟨?_, ?_, ?_, ?_⟩, kk⟩
  · intro h0; rw [h0] at kk
    have : kap (0:E8) 0 = 0 := by simp [kap]
    rw [this] at kk; exact H0.ne (by exact_mod_cast kk)
  · show B _ (_ • _) = _; rw [map_smul, b3, smul_smul]; push_cast; rw [inv_mul_cancel₀ N1, one_smul]
  · show B _ _ = _; rw [b1, ← Nat.cast_smul_eq_nsmul ℂ]; push_cast; rfl
  · show B _ (_ • _) = _; rw [map_smul, b2, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, ← neg_smul]
    push_cast; congr 1; ring
end

/-! ### Index -/
theorem kap_symm (u v : E8) : kap u v = kap v u := LinearMap.trace_mul_comm _ _ _
theorem ad_lie (u v : E8) : B (B u v) = B u * B v - B v * B u := by
  ext t; show B (B u v) t = B u (B v t) - B v (B u t); rw [jacobi u v t]; abel
theorem kap_inv (u v t : E8) : kap (B u v) t = kap u (B v t) := by
  have a : LinearMap.trace ℂ E8 ((B u * B v) * B t) = LinearMap.trace ℂ E8 (B u * (B v * B t)) := by rw [mul_assoc]
  have c : LinearMap.trace ℂ E8 ((B v * B u) * B t) = LinearMap.trace ℂ E8 (B u * (B t * B v)) := by
    rw [mul_assoc, LinearMap.trace_mul_comm, mul_assoc]
  unfold kap; rw [ad_lie, ad_lie, sub_mul, mul_sub, map_sub, map_sub, a, c]
theorem kap_add (u v t : E8) : kap (u+v) t = kap u t + kap v t := by
  unfold kap; rw [map_add, add_mul, map_add]
theorem kap_smul (c : ℂ) (u t : E8) : kap (c•u) t = c * kap u t := by
  unfold kap; rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul]
theorem idx {W : LieSubalgebra ℂ E8} (hW : Module.finrank ℂ W = 3) {h e f h' e' f' : E8}
    (t : IsSl2Triple h e f) (t' : IsSl2Triple h' e' f') (hh : h ∈ W) (he : e ∈ W) (hf : f ∈ W)
    (hh' : h' ∈ W) (he' : e' ∈ W) : kap h' h' = kap h h := by
  have r1 : B e f = h := t.lie_e_f
  have r2 : B h e = (2:ℂ) • e := by have := t.lie_h_e_nsmul; rwa [← Nat.cast_smul_eq_nsmul ℂ] at this
  have r3 : B h f = (-2:ℂ) • f := by
    have := t.lie_h_f_nsmul; rw [← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul] at this; exact this
  have r4 : B h' e' = (2:ℂ) • e' := by have := t'.lie_h_e_nsmul; rwa [← Nat.cast_smul_eq_nsmul ℂ] at this
  have h0 := t.h_ne_zero
  have e0 : e ≠ 0 := by rintro rfl; apply h0; rw [← r1]; simp
  have f0 : f ≠ 0 := by rintro rfl; apply h0; rw [← r1]; simp
  have e0' : e' ≠ 0 := by rintro rfl; apply t'.h_ne_zero; rw [← t'.lie_e_f]; simp
  have r2' : B e h = (-2:ℂ) • e := by rw [skew, r2, neg_smul]
  have r3' : B f h = (2:ℂ) • f := by rw [skew, r3, neg_smul, neg_neg]
  have r1' : B f e = -h := by rw [skew, r1]
  -- linear independence through ad h
  have li : ∀ x y z : ℂ, x•h + y•e + z•f = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
    intro x y z hz
    have a1 := congrArg (B h) hz
    simp only [map_add, map_smul, self, r2, r3, smul_zero, zero_add, map_zero, smul_smul] at a1
    have a2 := congrArg (B h) a1
    simp only [map_add, map_smul, r2, r3, map_zero, smul_smul] at a2
    have y0 : y • e = 0 := by
      have : (8:ℂ) • (y • e) = 0 := by
        calc (8:ℂ) • (y • e) = (2:ℂ) • ((y*2)•e + (z*(-2))•f) + ((y*2*2)•e + (z*(-2)*(-2))•f) := by module
          _ = 0 := by rw [a1, a2]; simp
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    have y1 := (smul_eq_zero.mp y0).resolve_right e0
    subst y1
    have z1 : z = 0 := by
      have : (z*(-2)) • f = 0 := by simpa using a1
      have := (smul_eq_zero.mp this).resolve_right f0
      linear_combination (-1/2:ℂ) * this
    subst z1
    exact ⟨(smul_eq_zero.mp (by simpa using hz)).resolve_right h0, rfl, rfl⟩
  have LI : LinearIndependent ℂ (![⟨h,hh⟩, ⟨e,he⟩, ⟨f,hf⟩] : Fin 3 → W) := by
    rw [Fintype.linearIndependent_iff]; intro g hz
    rw [Fin.sum_univ_three] at hz
    have := congrArg (Subtype.val) hz
    obtain ⟨a, b', c⟩ := li (g 0) (g 1) (g 2) this
    intro i; fin_cases i <;> assumption
  have sp : ∀ v ∈ W, ∃ x y z : ℂ, v = x•h + y•e + z•f := by
    intro v hv
    have top := LI.span_eq_top_of_card_eq_finrank' (by rw [hW]; rfl)
    have m : (⟨v,hv⟩ : W) ∈ Submodule.span ℂ (Set.range (![⟨h,hh⟩, ⟨e,he⟩, ⟨f,hf⟩] : Fin 3 → W)) := by
      rw [top]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp m
    rw [Fin.sum_univ_three] at hc
    exact ⟨c 0, c 1, c 2, (congrArg Subtype.val hc).symm⟩
  obtain ⟨x, y, z, eh⟩ := sp h' hh'
  obtain ⟨p, q, r, ee⟩ := sp e' he'
  have key : (y*r - z*q - 2*p)•h + (2*x*q - 2*y*p - 2*q)•e + (2*z*p - 2*x*r - 2*r)•f = 0 := by
    have k := r4
    rw [eh, ee] at k
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, self, r1, r2, r3, r1', r2', r3'] at k
    rw [← sub_eq_zero] at k; rw [← k]; module
  obtain ⟨E1, E2, E3⟩ := li _ _ _ key
  have D : x^2 + y*z = 1 := by
    have Dp : (x^2+y*z-1)*p = 0 := by grind
    have Dq : (x^2+y*z-1)*q = 0 := by grind
    have Dr : (x^2+y*z-1)*r = 0 := by grind
    by_contra hne
    have hne : x^2+y*z-1 ≠ 0 := sub_ne_zero.mpr hne
    apply e0'
    rw [ee, (mul_eq_zero.mp Dp).resolve_left hne, (mul_eq_zero.mp Dq).resolve_left hne,
      (mul_eq_zero.mp Dr).resolve_left hne]; simp
  have khe : kap h e = 0 := by
    have := kap_inv h e h; rw [r2, r2', kap_smul, kap_symm h, kap_smul, kap_symm e h] at this
    linear_combination (1/4:ℂ) * this
  have khf : kap h f = 0 := by
    have := kap_inv h f h; rw [r3, r3', kap_smul, kap_symm h, kap_smul, kap_symm f h] at this
    linear_combination (-1/4:ℂ) * this
  have kee : kap e e = 0 := by
    have := kap_inv h e e; rw [r2, self, kap_smul, kap_symm h, show kap 0 h = 0 by simp [kap]] at this
    linear_combination (1/2:ℂ) * this
  have kff : kap f f = 0 := by
    have := kap_inv h f f; rw [r3, self, kap_smul, kap_symm h, show kap 0 h = 0 by simp [kap]] at this
    linear_combination (-1/2:ℂ) * this
  have kef : 2 * kap e f = kap h h := by
    have := kap_inv e f h; rw [r1, r3', kap_symm e, kap_smul, kap_symm f e] at this; exact this.symm
  have ex : ∀ v, kap h' v = x * kap h v + y * kap e v + z * kap f v := fun v => by
    rw [eh, kap_add, kap_add, kap_smul, kap_smul, kap_smul]
  rw [ex, kap_symm h h', kap_symm e h', kap_symm f h', ex, ex, ex, khe, khf, kee, kff, kap_symm e h, khe,
    kap_symm f h, khf, kap_symm f e]
  linear_combination (y*z) * kef + kap h h * D
end E8Hom
