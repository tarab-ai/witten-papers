import E8Hom.Alg
import E8Hom.Group
import E8Hom.Dat
/-! Every table that passes the checks gives a homomorphism SL(2,5) → Aut(𝔢₈), for each primitive 10th root of unity. -/
namespace E8Hom
open Matrix
/-- The automorphisms of the Lie algebra, as a group of linear maps. -/
def AutE8 : Subgroup (E8 ≃ₗ[ℂ] E8) where
  carrier := {F | ∀ x y, F ⁅x, y⁆ = ⁅F x, F y⁆}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {F G} hF hG x y => by
    show F (G _) = ⁅F (G x), F (G y)⁆; rw [hG, hF]
  inv_mem' := fun {F} hF x y => by
    show F.symm _ = ⁅F.symm x, F.symm y⁆
    rw [LinearEquiv.symm_apply_eq, hF, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
theorem mem_Aut (F : AutE8) : Pres (F.1 : E8 →ₗ[ℂ] E8) := F.2

variable {d : Dat} (ok : d.OK)
include ok in
theorem w_lt (i : ℕ) : d.w i < 10 := by
  by_cases h : i < 248
  · exact Nat.le_of_ble_eq_true (upTo_spec ok.w i h)
  · unfold Dat.w; rw [look_ge _ _ (by omega)]; norm_num
attribute [local irreducible] cell look gens Dat.S Dat.U Dat.w

/-- A primitive 10th root of unity. -/
structure Rt (α : ℂ) : Prop where
  h5 : α^5 = -1
  h4 : α^4 = α^3 - α^2 + α - 1
theorem root : ∃ α : ℂ, Rt α := by
  have h := Complex.isPrimitiveRoot_exp 10 (by norm_num)
  set α := Complex.exp (2 * Real.pi * Complex.I / (10:ℕ))
  have h10 : α^10 = 1 := h.pow_eq_one
  have h5 : α^5 ≠ 1 := h.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h2 : α^2 ≠ 1 := h.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have e5 : α^5 = -1 := by
    have : (α^5 - 1) * (α^5 + 1) = 0 := by linear_combination h10
    rcases mul_eq_zero.mp this with e | e
    · exact absurd (sub_eq_zero.mp e) h5
    · exact eq_neg_of_add_eq_zero_left e
  refine ⟨α, e5, ?_⟩
  have : (α + 1) * (α^4 - α^3 + α^2 - α + 1) = 0 := by linear_combination e5
  rcases mul_eq_zero.mp this with e | e
  · exact absurd (by rw [eq_neg_of_add_eq_zero_left e]; norm_num) h2
  · linear_combination e

section
variable (α : ℂ)
noncomputable def fA (u : ZA) : ℂ := u.x0 + u.x1*α + u.x2*α^2 + u.x3*α^3
theorem fA_add (u v : ZA) : fA α (u+v) = fA α u + fA α v := by
  show ((u.x0+v.x0 : ℤ):ℂ) + ((u.x1+v.x1 : ℤ):ℂ)*α + ((u.x2+v.x2 : ℤ):ℂ)*α^2 + ((u.x3+v.x3 : ℤ):ℂ)*α^3 = _
  unfold fA; push_cast; ring
variable (d) in
noncomputable def Dg (β : ℂ) : E8 →ₗ[ℂ] E8 := lin fun j => β^(d.w j) • b j
theorem Dg_b (β : ℂ) (j : ℕ) : Dg d β (b j) = β^(d.w j) • b j :=
  lin_b _ (fun k hk => by rw [b_ge hk, smul_zero]) j
theorem Dg_sZ {β : ℂ} (hβ : β^10 = 1) (m : ℕ) (l : SV ℤ) (h : ∀ p ∈ l, m % 10 = d.w p.1) :
    Dg d β (sZ l) = β^m • sZ l := by
  have e : β^(m%10) = β^m := by
    conv_rhs => rw [← Nat.div_add_mod m 10, pow_add, pow_mul, hβ, one_pow, one_mul]
  induction l with
  | nil => rw [sZ_nil, map_zero, smul_zero]
  | cons p l ih =>
    rw [sZ_cons, map_add, map_smul, Dg_b, ← h p (by simp), e, ih (fun q hq => h q (by simp [hq])), smul_add,
      smul_comm]
include ok in
theorem Dg_pres {β : ℂ} (hβ : β^10 = 1) : Pres (Dg d β) := by
  apply pres_of_gens; intro z hz
  have e : (Dg d β).comp (B (b z)) = (B (Dg d β (b z))).comp (Dg d β) := by
    apply ext_b; intro j hj
    show Dg d β (B (b z) (b j)) = B (Dg d β (b z)) (Dg d β (b j))
    rw [Dg_b, Dg_b, map_smul, map_smul, LinearMap.smul_apply, B_b, Dg_sZ hβ (d.w z + d.w j), smul_smul, ← pow_add]
    · rw [add_comm]
    · intro p hp
      exact Nat.eq_of_beq_eq_true (List.all_eq_true.mp (upTo_spec (allL_spec ok.D z hz) j hj) p hp)
  intro y; exact LinearMap.congr_fun e y

noncomputable def mat (F : ℕ → SV ℤ) : E8 →ₗ[ℂ] E8 := lin fun j => sZ (F j)
theorem mat_b {F : ℕ → SV ℤ} (h : ∀ k, 248 ≤ k → F k = []) (j : ℕ) : mat F (b j) = sZ (F j) :=
  lin_b _ (fun k hk => by rw [h k hk]; rfl) j
theorem U_ge (k : ℕ) (h : 248 ≤ k) : d.U k = [] := by unfold Dat.U; exact look_ge _ _ h
theorem S_ge (k : ℕ) (h : 248 ≤ k) : d.S k = [] := by unfold Dat.S; exact look_ge _ _ h
theorem mat_pres {F : ℕ → SV ℤ} (h : ∀ k, 248 ≤ k → F k = []) (k : allL gens (cH F) = true) : Pres (mat F) := by
  apply pres_of_gens
  intro z hz
  have e : (mat F).comp (B (b z)) = (B (mat F (b z))).comp (mat F) := by
    apply ext_b; intro j hj
    have := neg1 _ _ (upTo_spec (allL_spec k z hz) j hj)
    rw [sZ_ap (mat F) (mat_b h), sem_br, sZ_nil, add_zero] at this
    show mat F (B (b z) (b j)) = B (mat F (b z)) (mat F (b j))
    rw [B_b, this, mat_b h, mat_b h]
  intro y; exact LinearMap.congr_fun e y
theorem Pres.comp {F G : E8 →ₗ[ℂ] E8} (hF : Pres F) (hG : Pres G) : Pres (F * G) := fun x y => by
  show F (G _) = B (F (G x)) (F (G y)); rw [hG, hF]
theorem Pres.one : Pres 1 := fun _ _ => rfl
theorem Pres.pow {F : E8 →ₗ[ℂ] E8} (hF : Pres F) (n : ℕ) : Pres (F^n) := by
  induction n with
  | zero => exact Pres.one
  | succ n ih => rw [pow_succ]; exact ih.comp hF

variable (d) in
noncomputable def sL : E8 →ₗ[ℂ] E8 := mat d.S * Dg d α⁻¹
variable (d) in
noncomputable def gL : E8 →ₗ[ℂ] E8 := Dg d α * mat d.U

variable {α} (rt : Rt α)
include rt
theorem fA_mul (u v : ZA) : fA α (u*v) = fA α u * fA α v := by
  have : u*v = ⟨u.x0*v.x0 - (u.x1*v.x3 + u.x2*v.x2 + u.x3*v.x1) - (u.x2*v.x3 + u.x3*v.x2),
    u.x0*v.x1 + u.x1*v.x0 + (u.x1*v.x3 + u.x2*v.x2 + u.x3*v.x1) - u.x3*v.x3,
    u.x0*v.x2 + u.x1*v.x1 + u.x2*v.x0 - (u.x1*v.x3 + u.x2*v.x2 + u.x3*v.x1),
    u.x0*v.x3 + u.x1*v.x2 + u.x2*v.x1 + u.x3*v.x0 + (u.x1*v.x3 + u.x2*v.x2 + u.x3*v.x1)⟩ := rfl
  rw [this]; unfold fA; push_cast
  linear_combination (-(u.x1*v.x3 + u.x2*v.x2 + u.x3*v.x1 : ℂ)) * rt.h4 - (u.x2*v.x3 + u.x3*v.x2 : ℂ) * rt.h5
    - (u.x3*v.x3 : ℂ) * α * rt.h5
theorem fA_mon (c : ℤ) (k : ℕ) (hk : k < 10) : fA α (mon c k) = c * α^k := by
  interval_cases k <;> simp only [mon, fA] <;> push_cast
  · ring
  · ring
  · ring
  · ring
  · linear_combination (-(c:ℂ)) * rt.h4
  · linear_combination (-(c:ℂ)) * rt.h5
  · linear_combination (-(c:ℂ)) * α * rt.h5
  · linear_combination (-(c:ℂ)) * α^2 * rt.h5
  · linear_combination (-(c:ℂ)) * α^3 * rt.h5
  · linear_combination (-(c:ℂ)) * α^4 * rt.h5 + (c:ℂ) * rt.h4
include ok in
theorem gL_b (j : ℕ) : gL d α (b j) = sem (fA α) (d.gf j) := by
  show Dg d α (mat d.U (b j)) = _
  rw [mat_b U_ge]; unfold Dat.gf
  induction d.U j with
  | nil => rw [sZ_nil, map_zero]; rfl
  | cons p l ih =>
    rw [sZ_cons, map_add, ih, map_smul, Dg_b, List.map_cons, sem_cons, fA_mon rt _ _ (w_lt ok _), smul_smul]
include ok in
theorem sL_b (j : ℕ) : sL d α (b j) = sem (fA α) (d.sf j) := by
  have h10 : α^10 = 1 := by linear_combination (α^5 - 1) * rt.h5
  have e : (α⁻¹)^(d.w j) = α^((10 - d.w j) % 10) := by
    have hw := w_lt ok j
    have e1 : α^((10 - d.w j) % 10) = α^(10 - d.w j) := by
      conv_rhs => rw [← Nat.div_add_mod (10 - d.w j) 10, pow_add, pow_mul, h10, one_pow, one_mul]
    rw [e1, inv_pow]; apply inv_eq_of_mul_eq_one_left
    rw [← pow_add, Nat.sub_add_cancel hw.le, h10]
  show mat d.S (Dg d α⁻¹ (b j)) = _
  rw [Dg_b, map_smul, mat_b S_ge, e]; unfold Dat.sf
  induction d.S j with
  | nil => rw [sZ_nil, smul_zero]; rfl
  | cons p l ih =>
    rw [sZ_cons, smul_add, ih, List.map_cons, sem_cons, fA_mon rt _ _ (Nat.mod_lt _ (by norm_num)), smul_smul,
      mul_comm]
include ok in
theorem s_ap (l : SV ZA) : sem (fA α) (ap d.sf l) = sL d α (sem (fA α) l) :=
  sem_ap (fA_add α) (fA_mul rt) _ (sL_b ok rt) l
include ok in
theorem g_ap (l : SV ZA) : sem (fA α) (ap d.gf l) = gL d α (sem (fA α) l) :=
  sem_ap (fA_add α) (fA_mul rt) _ (gL_b ok rt) l
include ok in
theorem g_it (n : ℕ) (l : SV ZA) : sem (fA α) (d.it n l) = (gL d α ^ n) (sem (fA α) l) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => unfold Dat.it; rw [ih, g_ap ok rt, pow_succ]; rfl
omit rt in
theorem e1_sem (z : ℕ) : sem (fA α) (e1 z) = b z := by simp [e1, fA]
omit rt in
theorem isZA_sem {l : SV ZA} (h : isZA l = true) : sem (fA α) l = 0 := by
  have i0s : ∀ c : ℤ, i0 c = true → c = 0 := by
    intro c hc
    rcases c with (_|n)|n
    · rfl
    · exact absurd hc Bool.false_ne_true
    · exact absurd hc Bool.false_ne_true
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k, c⟩ := p
    unfold isZA at h; simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨a, b'⟩, c'⟩, d⟩, e⟩ := h
    rw [sem_cons, ih e]; simp only [fA, i0s _ a, i0s _ b', i0s _ c', i0s _ d]; simp
theorem eqA_sem {l m : SV ZA} (h : eqA l m = true) : sem (fA α) l = sem (fA α) m := by
  have := isZA_sem (α := α) h
  rw [sem_axpy (fA_add α) (fA_mul rt)] at this
  have e : fA α ⟨-1,0,0,0⟩ = -1 := by simp [fA]
  rw [e, neg_smul, one_smul] at this; exact neg_add_eq_zero.mp this


theorem Rt.h10 : α^10 = 1 := by linear_combination (α^5 - 1) * rt.h5
include ok in
theorem psL : Pres (sL d α) := (mat_pres S_ge ok.S).comp (Dg_pres ok (by rw [inv_pow, rt.h10, inv_one]))
include ok in
theorem pgL : Pres (gL d α) := (Dg_pres ok rt.h10).comp (mat_pres U_ge ok.U)
include ok in
theorem hom_exists : ∃ ρ : Γ →* AutE8, ((ρ s₀).1 : E8 →ₗ[ℂ] E8) = sL d α ∧ ((ρ g₀).1 : E8 →ₗ[ℂ] E8) = gL d α := by
  have ps := psL ok rt
  have pg := pgL ok rt
  have q1 : sL d α * sL d α = gL d α ^ 5 := by
    apply eq_of_gens (ps.comp ps) (pg.pow 5); intro z hz
    have := eqA_sem rt (allL_spec ok.r1 z hz)
    rw [s_ap ok rt, s_ap ok rt, g_it ok rt, e1_sem] at this; exact this
  have q2 : sL d α * (gL d α * (sL d α * (gL d α * (sL d α * gL d α)))) = sL d α * sL d α := by
    apply eq_of_gens (ps.comp (pg.comp (ps.comp (pg.comp (ps.comp pg))))) (ps.comp ps); intro z hz
    have := eqA_sem rt (allL_spec ok.r2 z hz)
    simp only [s_ap ok rt, g_ap ok rt, e1_sem] at this; exact this
  have q3 : sL d α * (sL d α * (sL d α * sL d α)) = 1 := by
    apply eq_of_gens (ps.comp (ps.comp (ps.comp ps))) Pres.one; intro z hz
    have := eqA_sem rt (allL_spec ok.r3 z hz)
    simp only [s_ap ok rt, e1_sem] at this; exact this
  have q4 : gL d α ^ 10 = 1 := by
    rw [show (10:ℕ) = 5 + 5 from rfl, pow_add, ← q1, ← q3]; simp only [mul_assoc]
  have qa : (sL d α * (sL d α * sL d α)) * sL d α = 1 := by rw [mul_assoc, mul_assoc]; exact q3
  have qb : gL d α * gL d α ^ 9 = 1 := (pow_succ' (gL d α) 9).symm.trans q4
  have qc : gL d α ^ 9 * gL d α = 1 := (pow_succ (gL d α) 9).symm.trans q4
  let sE : E8 ≃ₗ[ℂ] E8 := LinearEquiv.ofLinearMap (sL d α) (sL d α * (sL d α * sL d α)) q3 qa
  let gE : E8 ≃ₗ[ℂ] E8 := LinearEquiv.ofLinearMap (gL d α) (gL d α ^ 9) qb qc
  have cs : ∀ x, sE x = sL d α x := fun _ => rfl
  have cg : ∀ x, gE x = gL d α x := fun _ => rfl
  have cgn : ∀ n x, (gE ^ n) x = (gL d α ^ n) x := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ, pow_succ]; show (gE^n) (gE x) = (gL d α ^ n) (gL d α x); rw [ih, cg]
  let sP : AutE8 := ⟨sE, ps⟩
  let gP : AutE8 := ⟨gE, pg⟩
  have rel : Rel sP gP := by
    refine ⟨Subtype.ext (LinearEquiv.ext fun x => ?_), Subtype.ext (LinearEquiv.ext fun x => ?_),
      Subtype.ext (LinearEquiv.ext fun x => ?_)⟩
    · exact (LinearMap.congr_fun q1 x).trans (cgn 5 x).symm
    · exact (LinearMap.congr_fun (q2.trans q1) x).trans (cgn 5 x).symm
    · exact (cgn 10 x).trans (LinearMap.congr_fun q4 x)
  obtain ⟨ρ, hs, hg⟩ := exists_hom rel
  exact ⟨ρ, by rw [hs]; rfl, by rw [hg]; rfl⟩

/-! Traces. -/
noncomputable def toFn : E8 ≃ₗ[ℂ] (Fin 248 → ℂ) where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
noncomputable def bas : Module.Basis (Fin 248) ℂ E8 := Module.Basis.ofEquivFun toFn
omit rt in
theorem bas_b (i : Fin 248) : bas i = b i.val := by
  funext j
  have e : bas i = (Pi.single i (1:ℂ) : Fin 248 → ℂ) := by unfold bas; rw [Module.Basis.coe_ofEquivFun]; rfl
  rw [e]
  show (Pi.single i (1:ℂ) : Fin 248 → ℂ) j = if j.val = i.val then 1 else 0
  simp [Pi.single_apply, Fin.ext_iff]
omit rt in
theorem fA_z0 : fA α z0 = 0 := by simp [fA, z0]
omit rt in
theorem coef_sem (l : SV ZA) (i : Fin 248) : (sem (fA α) l) i = fA α (coef i.val l) := by
  induction l with
  | nil => exact (fA_z0 (α := α)).symm
  | cons p l ih =>
    obtain ⟨j, c⟩ := p
    have e : (sem (fA α) ((j,c)::l)) i = fA α c * (if i.val = j then 1 else 0) + (sem (fA α) l) i := rfl
    have e2 : coef i.val ((j,c)::l) = bif Nat.beq j i.val then c + coef i.val l else coef i.val l := rfl
    rw [e, ih, e2]
    cases h : Nat.beq j i.val
    · have : i.val ≠ j := fun e => by subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h
      simp [this]
    · have := Nat.eq_of_beq_eq_true h; subst this; simp [fA_add]
omit rt in
theorem trA_sum (f : ℕ → SV ZA) (n : ℕ) (t : ZA) :
    fA α (trA f n t) = ∑ k ∈ Finset.range n, fA α (coef k (f k)) + fA α t := by
  induction n generalizing t with
  | zero => simp [trA]
  | succ n ih => unfold trA; rw [ih, fA_add, Finset.sum_range_succ]; ring
omit rt in
theorem trace_sem {F : E8 →ₗ[ℂ] E8} {f : ℕ → SV ZA} (h : ∀ k, F (b k) = sem (fA α) (f k)) :
    LinearMap.trace ℂ E8 F = fA α (trA f 248 z0) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ bas, trA_sum, fA_z0, add_zero, ← Fin.sum_univ_eq_sum_range (fun k => fA α (coef k (f k)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, bas_b, h, ← coef_sem]; rfl
end
end E8Hom
