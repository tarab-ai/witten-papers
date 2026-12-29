import E8Hom.Fix
import E8Hom.RChk
/-! The order-5 invariant: how T = ρ(g₀)² sits in Aut(𝔢₈). -/
namespace E8Hom
open Matrix
local notation "tr" => LinearMap.trace ℂ E8
abbrev EndE := E8 →ₗ[ℂ] E8
/-- Some nonzero fixed vector u of T satisfies 60·tr(ad u ad v T) = C·tr(ad u ad v) for all fixed v. -/
def RP (C : ℂ) (T : EndE) : Prop :=
  ∃ u : E8, u ≠ 0 ∧ T u = u ∧ ∀ v, T v = v → 60 * tr (B u * B v * T) = C * kap u v

theorem ad_conj {φ ψ : EndE} (hφ : Pres φ) (h1 : ψ * φ = 1) (h2 : φ * ψ = 1) (u : E8) :
    B (φ u) = φ * B u * ψ := by
  ext t
  show B (φ u) t = φ (B u (ψ t))
  rw [hφ, show φ (ψ t) = t from LinearMap.congr_fun h2 t]
theorem tr_conj {φ ψ : EndE} (h1 : ψ * φ = 1) (F : EndE) : tr (φ * F * ψ) = tr F := by
  rw [mul_assoc, LinearMap.trace_mul_comm, mul_assoc, h1, mul_one]
theorem kap_conj {φ ψ : EndE} (hφ : Pres φ) (h1 : ψ * φ = 1) (h2 : φ * ψ = 1) (u v : E8) :
    kap (φ u) (φ v) = kap u v := by
  unfold kap; rw [ad_conj hφ h1 h2, ad_conj hφ h1 h2, ← tr_conj h1 (B u * B v)]
  congr 1
  calc φ * B u * ψ * (φ * B v * ψ) = φ * B u * (ψ * φ) * (B v * ψ) := by simp only [mul_assoc]
    _ = _ := by rw [h1]; simp only [mul_assoc, mul_one, one_mul]
theorem RP_conj {C : ℂ} {T T' φ ψ : EndE} (hφ : Pres φ) (h1 : ψ * φ = 1) (h2 : φ * ψ = 1)
    (e : φ * T = T' * φ) (h : RP C T) : RP C T' := by
  obtain ⟨u, u0, hu, H⟩ := h
  have a1 : ∀ x, ψ (φ x) = x := fun x => LinearMap.congr_fun h1 x
  have a2 : ∀ x, φ (ψ x) = x := fun x => LinearMap.congr_fun h2 x
  have ee : ∀ x, φ (T x) = T' (φ x) := fun x => LinearMap.congr_fun e x
  refine ⟨φ u, fun h0 => u0 (by rw [← a1 u, h0, map_zero]), by rw [← ee, hu], fun v' hv' => ?_⟩
  have hv : T (ψ v') = ψ v' := by
    have := ee (ψ v'); rw [a2, hv'] at this; rw [← a1 (T (ψ v')), this]
  have T'e : T' = φ * T * ψ := by rw [e, mul_assoc, h2, mul_one]
  have key := H (ψ v') hv
  have k1 : kap (φ u) v' = kap u (ψ v') := by
    conv_lhs => rw [← a2 v']
    exact kap_conj hφ h1 h2 _ _
  have k2 : tr (B (φ u) * B v' * T') = tr (B u * B (ψ v') * T) := by
    conv_lhs => rw [← a2 v']
    rw [ad_conj hφ h1 h2, ad_conj hφ h1 h2, T'e, ← tr_conj h1 (B u * B (ψ v') * T)]
    congr 1
    calc φ * B u * ψ * (φ * B (ψ v') * ψ) * (φ * T * ψ)
        = φ * B u * (ψ * φ) * B (ψ v') * (ψ * φ) * (T * ψ) := by simp only [mul_assoc]
      _ = _ := by rw [h1]; simp only [mul_assoc, mul_one, one_mul]
  rw [k1, k2]; exact key

/-! ### The generic torus -/
theorem allB {l : List (ℕ × ℤ)} {p : ℕ × ℤ → Bool} (h : l.all p = true) : ∀ q ∈ l, p q = true := List.all_eq_true.mp h
attribute [local irreducible] cell look gens Dat.S Dat.U Dat.w Wt
section
variable (kWg : allL gens cWg = true) (kWo : upTo 248 cWo = true)
noncomputable def Tw (s : ℤ) : EndE := lin fun j => ((2:ℂ)^(s * Wt j)) • b j
theorem Tw_b (s : ℤ) (j : ℕ) : Tw s (b j) = ((2:ℂ)^(s * Wt j)) • b j :=
  lin_b _ (fun k hk => by rw [b_ge hk, smul_zero]) j
theorem Tw_sZ (s m : ℤ) (l : SV ℤ) (h : ∀ p ∈ l, m = Wt p.1) : Tw s (sZ l) = ((2:ℂ)^(s*m)) • sZ l := by
  induction l with
  | nil => rw [sZ_nil, map_zero, smul_zero]
  | cons p l ih =>
    rw [sZ_cons, map_add, map_smul, Tw_b, ← h p (by simp), ih (fun q hq => h q (by simp [hq])), smul_add, smul_comm]
include kWg in
theorem Tw_pres (s : ℤ) : Pres (Tw s) := by
  apply pres_of_gens; intro z hz
  have e : (Tw s).comp (B (b z)) = (B (Tw s (b z))).comp (Tw s) := by
    apply ext_b; intro j hj
    show Tw s (B (b z) (b j)) = B (Tw s (b z)) (Tw s (b j))
    rw [Tw_b, Tw_b, map_smul, map_smul, LinearMap.smul_apply, B_b, Tw_sZ s (Wt z + Wt j), smul_smul,
      ← zpow_add₀ two_ne_zero]
    · congr 2; ring
    · intro p hp
      exact of_decide_eq_true (allB (upTo_spec (allL_spec kWg z hz) j hj) p hp)
  intro y; exact LinearMap.congr_fun e y
theorem Tw_inv (s : ℤ) : Tw s * Tw (-s) = 1 := by
  apply ext_b; intro j _
  show Tw s (Tw (-s) (b j)) = b j
  rw [Tw_b, map_smul, Tw_b, smul_smul, ← zpow_add₀ two_ne_zero]; simp
include kWg in
/-- Weight argument: the trace vanishes unless the weights cancel. -/
theorem tr_zero {T : EndE} (hT : Tw 1 * T = T * Tw 1) {i j : ℕ} (h : Wt i + Wt j ≠ 0) :
    tr (B (b i) * B (b j) * T) = 0 := by
  have h2 := Tw_inv 1
  have h1 : Tw (-1) * Tw 1 = 1 := by have := Tw_inv (-1); rwa [neg_neg] at this
  have hp := Tw_pres kWg 1
  have a : tr (B (Tw 1 (b i)) * B (Tw 1 (b j)) * T) = tr (B (b i) * B (b j) * T) := by
    rw [ad_conj hp h1 h2, ad_conj hp h1 h2, ← tr_conj h1 (B (b i) * B (b j) * T)]
    refine congrArg (LinearMap.trace ℂ E8) ?_
    calc Tw 1 * B (b i) * Tw (-1) * (Tw 1 * B (b j) * Tw (-1)) * T
        = Tw 1 * B (b i) * (Tw (-1) * Tw 1) * B (b j) * Tw (-1) * (T * (Tw 1 * Tw (-1))) := by
          have hz : T * (Tw 1 * Tw (-1)) = T := by rw [h2, mul_one]
          rw [hz]; simp only [mul_assoc]
      _ = Tw 1 * B (b i) * (Tw (-1) * Tw 1) * B (b j) * Tw (-1) * (Tw 1 * T) * Tw (-1) := by
          rw [hT]; simp only [mul_assoc]
      _ = Tw 1 * B (b i) * (Tw (-1) * Tw 1) * B (b j) * (Tw (-1) * Tw 1) * T * Tw (-1) := by
          simp only [mul_assoc]
      _ = _ := by rw [h1]; simp only [mul_assoc, mul_one, one_mul]
  rw [Tw_b, Tw_b, map_smul, map_smul] at a
  simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, one_mul] at a
  have : ((2:ℂ)^(Wt i + Wt j) - 1) * tr (B (b i) * B (b j) * T) = 0 := by
    rw [zpow_add₀ two_ne_zero]; linear_combination a
  refine (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr fun e => h ?_)
  have e' : ((2:ℝ)^(Wt i + Wt j)) = 1 := Complex.ofReal_injective (by push_cast; exact e)
  exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).mp e'

/-! ### The form q(u,v) = 60·tr(ad u ad v D²) - C·tr(ad u ad v) for the diagonal D -/
variable {d : Dat} {α : ℂ}
noncomputable def Q (d : Dat) (α C : ℂ) : E8 →ₗ[ℂ] E8 →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun u v => 60 * tr (B u * B v * (Dg d α * Dg d α)) - C * tr (B u * B v))
    (fun u u' v => by simp only [map_add, add_mul]; ring)
    (fun c u v => by simp only [map_smul, smul_mul_assoc, smul_eq_mul]; ring)
    (fun u v v' => by simp only [map_add, add_mul, mul_add]; ring)
    (fun c u v => by simp only [map_smul, smul_mul_assoc, mul_smul_comm, smul_eq_mul]; ring)
theorem Q_def (C : ℂ) (u v : E8) : Q d α C u v = 60 * tr (B u * B v * (Dg d α * Dg d α)) - C * tr (B u * B v) := rfl
theorem DD_b (j : ℕ) : (Dg d α * Dg d α) (b j) = α^(2*d.w j) • b j := by
  show Dg d α (Dg d α (b j)) = _; rw [Dg_b, map_smul, Dg_b, smul_smul, two_mul, pow_add]
theorem TwD : Tw 1 * (Dg d α * Dg d α) = (Dg d α * Dg d α) * Tw 1 := by
  apply ext_b; intro j _
  show Tw 1 ((Dg d α * Dg d α) (b j)) = (Dg d α * Dg d α) (Tw 1 (b j))
  rw [DD_b, Tw_b, map_smul, map_smul, Tw_b, DD_b, smul_comm]
include kWg in
theorem Q_zero (C : ℂ) {i j : ℕ} (h : Wt i + Wt j ≠ 0) : Q d α C (b i) (b j) = 0 := by
  have := tr_zero kWg (T := 1) (by rw [mul_one, one_mul]) h
  rw [mul_one] at this
  rw [Q_def, tr_zero kWg TwD h, this]; ring
theorem Q_val (rt : Rt α) (C : ZA) (j k : ℕ) : Q d α (fA α C) (b j) (b k) = fA α (d.qv C j k) := by
  have h10 := rt.h10
  have e : Q d α (fA α C) (b j) (b k)
      = tr ((60:ℂ) • (B (b j) * B (b k) * (Dg d α * Dg d α)) - (fA α C) • (B (b j) * B (b k))) := by
    rw [Q_def, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [e]
  refine trace_sem fun m => ?_
  unfold Dat.qf
  rw [sem_axpy (fA_add α) (fA_mul rt), sem_ap (fA_add α) (fA_mul rt) (B (b j)) (fun i => (cellA_sem j i).symm),
    cellA_sem, sem_nil, add_zero, fA_add, fA_mul rt, fA_mon rt _ _ (Nat.mod_lt _ (by norm_num))]
  have e1 : fA α ⟨-1,0,0,0⟩ = -1 := by simp [fA]
  have e2 : α^((2*d.w m)%10) = α^(2*d.w m) := by
    conv_rhs => rw [← Nat.div_add_mod (2*d.w m) 10, pow_add, pow_mul, h10, one_pow, one_mul]
  rw [e1, e2]
  show (60:ℂ) • (B (b j) (B (b k) ((Dg d α * Dg d α) (b m)))) - fA α C • B (b j) (B (b k) (b m)) = _
  rw [DD_b, map_smul, map_smul]; push_cast; module
theorem nz (rt : Rt α) {x : ZA} (h : Dat.nzv x = true) : fA α x ≠ 0 := by
  unfold Dat.nzv at h; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨h1, h3⟩, hn⟩ := h
  intro h0; apply hn
  have : ((x.x0*x.x0 - x.x0*x.x2 - x.x2*x.x2 : ℤ) : ℂ) = 0 := by
    unfold fA at h0; rw [h1, h3] at h0; push_cast at h0 ⊢
    have th : (α^2-α^3)^2 = 1 - (α^2 - α^3) := by
      linear_combination (α^2 - α - 1) * rt.h4 + 0 * rt.h5
    linear_combination (x.x0 - x.x2 - x.x2*(α^2-α^3) : ℂ) * h0 + (x.x2:ℂ)^2 * th
  exact_mod_cast this
theorem a5 (rt : Rt α) (k : ℕ) (h : α^(2*k) = 1) : k % 5 = 0 := by
  have hp : α^10 = 1 := rt.h10
  have e : α^(2*(k%5)) = 1 := by
    have : 2*k = 10*(k/5) + 2*(k%5) := by omega
    rw [this, pow_add, pow_mul, hp, one_pow, one_mul] at h; exact h
  have hl : k % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have h5 := rt.h5; have h4 := rt.h4
  have ne : α^2 ≠ 1 := by
    intro h2
    have : α = -1 := by linear_combination h5 - (α^3 + α) * h2
    rw [this] at h4; norm_num at h4
  generalize k % 5 = m at e hl ⊢
  interval_cases m
  · rfl
  · exact absurd (by simpa using e) ne
  · exfalso; apply ne; have e : α^4 = 1 := by simpa using e
    have ha : α = -1 := by linear_combination h5 - α * e
    rw [ha]; norm_num
  · exfalso; apply ne; have e : α^6 = 1 := by simpa using e
    linear_combination (α^6 + 1) * e - α^2 * (α^5 - 1) * h5
  · exfalso; apply ne; have e : α^8 = 1 := by simpa using e
    linear_combination (α^5-1) * h5 - α^2 * e
theorem E8_apply_sum (x : E8) (L : E8 →ₗ[ℂ] ℂ) : L x = ∑ i : Fin 248, x i * L (b i.val) := by
  conv_lhs => rw [sum_b x]
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
theorem fix_coord {x : E8} (h : (Dg d α * Dg d α) x = x) (i : Fin 248) : α^(2*d.w i.val) * x i = x i := by
  have e : (Dg d α * Dg d α) x = ∑ j : Fin 248, x j • (α^(2*d.w j.val) • b j.val) := by
    conv_lhs => rw [sum_b x]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, DD_b]
  have c := congrArg (fun y : E8 => y i) (e.symm.trans h)
  have s : (∑ j : Fin 248, x j • (α^(2*d.w j.val) • b j.val)) i
      = ∑ j : Fin 248, x j * (α^(2*d.w j.val) * (if i.val = j.val then 1 else 0)) :=
    Finset.sum_apply (M := fun _ : Fin 248 => ℂ) i Finset.univ (fun j => x j • (α^(2*d.w j.val) • b j.val))
  have c : (∑ j : Fin 248, x j • (α^(2*d.w j.val) • b j.val)) i = x i := c
  rw [s, Finset.sum_eq_single i] at c
  · rw [ite_eq_left rfl, mul_one, mul_comm] at c; exact c
  · intro j _ hj; rw [ite_eq_right (fun e => hj (Fin.ext e.symm))]; ring
  · simp
include kWg kWo in
theorem Q_opp (C : ℂ) (u : E8) {r : ℕ} (hr : r < 240) (h' : opp r < 248) (hoo : opp (opp r) = r) (ho : opp r < 240) :
    Q d α C u (b (opp r)) = u ⟨r, by omega⟩ * Q d α C (b r) (b (opp r)) := by
  have := E8_apply_sum u ((Q d α C).flip (b (opp r)))
  rw [LinearMap.flip_apply] at this; rw [this, Finset.sum_eq_single (⟨r, by omega⟩ : Fin 248)]
  · rfl
  · intro i _ hi
    rw [LinearMap.flip_apply, Q_zero kWg C, mul_zero]
    intro h0
    have k := upTo_spec (upTo_spec kWo (opp r) h') i.val i.isLt
    simp only [cWo, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at k
    rcases k with (k | ⟨_, k⟩) | ⟨k, _⟩
    · exact k (by rw [add_comm]; exact h0)
    · exact hi (Fin.ext (by rw [Nat.eq_of_beq_eq_true k, hoo]))
    · have := Nat.le_of_ble_eq_true k; omega
  · intro h; exact absurd (Finset.mem_univ _) h
theorem opp_facts {r : ℕ} (h : r < 240) : opp r < 240 ∧ opp (opp r) = r := by
  have key : ∀ m, opp m = if m < 120 then m + 120 else m - 120 := by
    intro m; unfold opp
    by_cases hm : m < 120
    · rw [show Nat.blt m 120 = true from Nat.ble_eq_true_of_le hm]; simp [hm]
    · have : Nat.blt m 120 = false := by
        rw [Bool.eq_false_iff]; intro e; exact hm (Nat.le_of_ble_eq_true e)
      rw [this]; simp [hm]
  rw [key, key]; split_ifs <;> omega
end
end E8Hom
