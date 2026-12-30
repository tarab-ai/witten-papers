/-
Context (true and complete): pure mathematics (low coefficients of Laurent series, in Lean 4).
Nothing here concerns cryptography or security.

Paper: `papers/e8-wall/e8-wall.tex`, Section 3.3: the zeros that contribute.
  * `lead_total`          the leading term of formula (3.1) times the character of `χ`
  * `lead_single_odd`     `V = S_k`, `k` odd
  * `lead_single_even`, `lead_single_even'`   `V = S_k`, `k` even, in two directions
  * `lead_pair`           `V = S_L ⊕ S_L'`, `L < L'` even
  * `lead_double`         `V = S_L ⊗ J₂`, `L` even
Nothing is assumed.
-/
import LeanCounts.Wall.LowTerms

namespace Counts
namespace Wall

variable {u : ℂ}

/-! ### The product of both characters -/

section Total

variable {S : AddSubmonoid Wt} {v : Wt} {Nf : ℕ}

/-- The leading term of formula (3.1) times the character of `χ`. The exponent is given by its
double. -/
theorem lead_total (hv : IsDir S v) (t : Fin Nf → ℂˣ) {T : Multiset (Wt × ℂ)}
    (hT : tot Prod.fst T = 0) (h : full (dat v) u T ∈ leads hv)
    (h' : ∀ x ∈ T, |x.1| ∈ S ∧ x.2 ≠ 0) {s : ℂˣ} (hs : full la u T = Additive.ofMul s)
    {E : Wt} (hE : 2 • E = -full ab u T - Nf • tot ab T) :
    Lead S v (s * ∏ i, (((t i)⁻¹ : ℂˣ) ^ T.card : ℂ) * (T.map (lc ((t i : ℂ) ^ 2))).prod) E
      (-full (jet1 v) u T + ∑ i, (T.map fun x => jet1 v (x.1, x.2 * (t i : ℂ) ^ 2)).sum)
      (-full (jet2 v) u T + ∑ i, (T.map fun x => if |x.1| = v then
        -zz (x.1, x.2 * (t i : ℂ) ^ 2) ^ 2 else
          if |x.1| = v + v then 2 * zz (x.1, x.2 * (t i : ℂ) ^ 2) else 0).sum)
      (formZ T u * lambdaChi T t) := by
  obtain ⟨X, hX, h1⟩ := lead_formZ hv hT h
  obtain ⟨Y, hY, h2⟩ := lead_lambdaChi hv t hT h'
  refine (h1.mul hv h2).congr ?_ ?_ rfl rfl
  · have h3 : full (fun x => Additive.ofMul (toU (lam x))) u T = Additive.ofMul s := hs
    rw [h3]; rfl
  · have h3 : (2 : ℕ) • (X + Nf • Y) = (2 : ℕ) • E := by
      rw [hE, nsmul_add, hX, nsmul_left_comm, hY, neg_nsmul, sub_eq_add_neg]
    refine wt_ext ?_ ?_
    · have h4 := congrArg degB h3
      rw [map_nsmul, map_nsmul, two_nsmul, two_nsmul] at h4
      omega
    · have h4 := congrArg degA h3
      rw [map_nsmul, map_nsmul, two_nsmul, two_nsmul] at h4
      omega

theorem sum_jet_eq_zero {T : Multiset (Wt × ℂ)} (h : ∀ x ∈ T, |x.1| ≠ v ∧ |x.1| ≠ v + v)
    (w : ℂ) : (T.map fun x => jet1 v (x.1, x.2 * w)).sum = 0 ∧
      (T.map fun x => if |x.1| = v then -zz (x.1, x.2 * w) ^ 2 else
          if |x.1| = v + v then 2 * zz (x.1, x.2 * w) else 0).sum = 0 := by
  refine ⟨Multiset.sum_eq_zero fun y hy => ?_, Multiset.sum_eq_zero fun y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    exact ite_eq_right (h x hx).1
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    simp only [ite_eq_right (h x hx).1, ite_eq_right (h x hx).2]

/-- The same if the fermions `χ` do not contribute to the numbers of `Jet`. -/
theorem lead_total' {δ : ℤ} (t : Fin Nf → ℂˣ) {T : Multiset (Wt × ℂ)}
    (hT : tot Prod.fst T = 0) (h : full (dat (wt 1 (-δ))) u T ∈ leads (isDir_cone δ))
    (h' : ∀ x ∈ T, |x.1| ∈ cone δ ∧ x.2 ≠ 0)
    (h0 : ∀ x ∈ T, |x.1| ≠ wt 1 (-δ) ∧ |x.1| ≠ wt 1 (-δ) + wt 1 (-δ))
    {s : ℂˣ} (hs : full la u T = Additive.ofMul s)
    {E : Wt} (hE : 2 • E = -full ab u T - Nf • tot ab T) {p : ℂ}
    (hp : full (jj δ) u T = (0, -p)) :
    Lead (cone δ) (wt 1 (-δ))
      (s * ∏ i, (((t i)⁻¹ : ℂˣ) ^ T.card : ℂ) * (T.map (lc ((t i : ℂ) ^ 2))).prod) E 0 p
      (formZ T u * lambdaChi T t) := by
  have h1 : full (jet1 (wt 1 (-δ))) u T = 0 :=
    ((map_full (jj δ) (AddMonoidHom.fst ℂ ℂ) T).symm.trans (congrArg Prod.fst hp))
  have h2 : full (jet2 (wt 1 (-δ))) u T = -p :=
    ((map_full (jj δ) (AddMonoidHom.snd ℂ ℂ) T).symm.trans (congrArg Prod.snd hp))
  refine (lead_total (isDir_cone δ) t hT h h' hs hE).congr rfl rfl ?_ ?_
  · rw [h1, Finset.sum_eq_zero fun i _ => (sum_jet_eq_zero h0 _).1]; simp
  · rw [h2, Finset.sum_eq_zero fun i _ => (sum_jet_eq_zero h0 _).2]; simp

end Total

/-! ### One string -/

theorem full_str {A : Type*} [AddCommGroup A] (f : Wt × ℂ → A) (L : ℕ) (a : ℤ) (z : ℂ) :
    full f u (str L a z) = tot f (hyper u) + dg f u L (a + a) (z * z) := by
  rw [full, net_str]

theorem hyper_eq {A : Type*} [AddCommGroup A] (f : Wt × ℂ → A) :
    tot f (hyper u) = f (wt 0 2, 1) + f (wt 2 0, 1) + f (wt 1 1, u) + f (wt 1 1, u⁻¹) := by
  simp only [tot, hyper, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
  abel

/-- `V = S_k`, `k` even: the centre of mass cancels. -/
theorem full_even {A : Type*} [AddCommGroup A] (f : Wt × ℂ → A) (m : ℕ) {z : ℂ}
    (hz : z * z = 1) : full f u (str (2 * m + 2) 0 z) =
      -(f (wt (-2) 2, 1) + f (wt 4 0, 1) + f (wt 3 1, u) + f (wt 3 1, u⁻¹)) -
        ∑ i ∈ Finset.range m, kk f u (4 * i + 6) 0 1 := by
  rw [full_str, hz, add_zero, hyper_eq]
  induction m with
  | zero =>
    simp only [dg, kk, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    norm_num only [one_mul]
    abel
  | succ m ih =>
    have h1 : (2 * (2 * m + 2 : ℕ) + 2 : ℤ) = 4 * m + 6 := by push_cast; ring
    rw [show 2 * (m + 1) + 2 = 2 * m + 2 + 2 by ring, dg, Finset.sum_range_succ, h1, ← sub_sub,
      ← ih]
    abel

/-- `V = S_k`, `k` odd. -/
theorem full_odd {A : Type*} [AddCommGroup A] (f : Wt × ℂ → A) (m : ℕ) {z : ℂ}
    (hz : z * z = 1) : full f u (str (2 * m + 1) 0 z) =
      -∑ i ∈ Finset.range m, kk f u (4 * i + 4) 0 1 := by
  rw [full_str, hz, add_zero, hyper_eq]
  induction m with
  | zero =>
    simp only [dg, hq, Finset.range_zero, Finset.sum_empty]
    norm_num only [one_mul]
    abel
  | succ m ih =>
    have h1 : (2 * (2 * m + 1 : ℕ) + 2 : ℤ) = 4 * m + 4 := by push_cast; ring
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, dg, Finset.sum_range_succ, h1, neg_add,
      ← ih]
    abel

/-- The exponents `0`, `(1, 0)` and those with `deg_β ≥ 2`. -/
def edge : AddSubmonoid Wt where
  carrier := {s | s = 0 ∨ s = wt 1 0 ∨ 2 ≤ degB s}
  add_mem' {s t} hs ht := by
    rcases hs with rfl | rfl | hs
    · rwa [zero_add]
    · rcases ht with rfl | rfl | ht
      · right; left; rw [add_zero]
      · right; right; exact le_rfl
      · right; right; rw [map_add, degB_wt]; omega
    · right; right
      have : 0 ≤ degB t := by
        rcases ht with rfl | rfl | ht
        · exact le_rfl
        · exact zero_le_one
        · omega
      rw [map_add]; omega
  zero_mem' := Or.inl rfl

theorem edge_cases {s : Wt} (hs : s ∈ edge) :
    degB s = 0 ∧ s = 0 ∨ degB s = 1 ∧ s = wt 1 0 ∨ 2 ≤ degB s := by
  rcases hs with h | h | h
  · exact Or.inl ⟨by rw [h]; rfl, h⟩
  · exact Or.inr (Or.inl ⟨by rw [h]; rfl, h⟩)
  · exact Or.inr (Or.inr h)

theorem isDir_edge : IsDir edge (wt 1 0) := by
  refine ⟨wt_pos_iff.2 (Or.inl one_pos), ?_, ?_, ?_⟩
  · intro s hs s' hs' h
    have h1 : degB s + degB s' = 0 := by rw [← map_add, h]; rfl
    rcases edge_cases hs with h2 | h2 | h2 <;> rcases edge_cases hs' with h3 | h3 | h3 <;>
      first | exact h2.2 | omega
  · intro s hs s' hs' h
    have h1 : degB s + degB s' = 1 := by rw [← map_add, h]; rfl
    rcases edge_cases hs with h2 | h2 | h2 <;> rcases edge_cases hs' with h3 | h3 | h3 <;>
      first | exact Or.inl h2.2 | exact Or.inr h2.2 | omega
  · intro s hs s' hs' h
    have h1 : degB s + degB s' = 2 := by rw [← map_add, h]; rfl
    rcases edge_cases hs with h2 | h2 | h2
    · exact Or.inl h2.2
    · exact Or.inr (Or.inl h2.2)
    · rcases edge_cases hs' with h3 | h3 | h3
      · right; right; rw [← h, h3.2, add_zero]
      · omega
      · omega

theorem abs_mem_edge {b a : ℤ} (h : 2 ≤ |b|) : |wt b a| ∈ edge := by
  right; right
  rcases lt_trichotomy b 0 with h1 | h1 | h1
  · rw [abs_wt_neg h1, degB_wt]; rwa [abs_of_neg h1] at h
  · rw [h1, abs_zero] at h; omega
  · rw [abs_wt_pos h1, degB_wt]; rwa [abs_of_pos h1] at h

theorem abs_mem_edge' (b : ℤ) : |wt b 0| ∈ edge := by
  rcases lt_trichotomy b 0 with h1 | h1 | h1
  · rcases eq_or_ne b (-1) with rfl | h2
    · rw [abs_wt_neg h1]; exact Or.inr (Or.inl rfl)
    · exact abs_mem_edge (by rw [abs_of_neg h1]; omega)
  · rw [h1, abs_wt_zero]; exact Or.inl rfl
  · rcases eq_or_ne b 1 with rfl | h2
    · rw [abs_wt_pos h1]; exact Or.inr (Or.inl rfl)
    · exact abs_mem_edge (by rw [abs_of_pos h1]; omega)

theorem kk_mem_edge (hu : u ≠ 0) {e : ℤ} (he : 4 ≤ e) :
    kk (dat (wt 1 0)) u e 0 1 ∈ leads isDir_edge := by
  have h : ∀ b a z, z ≠ 0 → 2 ≤ |b| → dat (wt 1 0) (wt b a, z) ∈ leads isDir_edge :=
    fun b a z hz hb => dat_mem _ (abs_mem_edge hb) hz
  have h1 : ∀ b : ℤ, b ≤ -2 → 2 ≤ |b| := fun b hb => by rw [abs_of_neg (by omega)]; omega
  have h2 : ∀ b : ℤ, 2 ≤ b → 2 ≤ |b| := fun b hb => by rw [abs_of_pos (by omega)]; omega
  have h3 : 1 * u ≠ 0 := by simpa using hu
  have h4 : 1 * u⁻¹ ≠ 0 := by simpa using hu
  exact add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
    (h _ _ _ one_ne_zero (h1 _ (by omega))) (h _ _ _ one_ne_zero (h1 _ (by omega))))
    (h _ _ _ one_ne_zero (h2 _ (by omega)))) (h _ _ _ one_ne_zero (h2 _ (by omega))))
    (h _ _ _ h3 (h2 _ (by omega)))) (h _ _ _ h4 (h2 _ (by omega))))
    (h _ _ _ h3 (h2 _ (by omega)))) (h _ _ _ h4 (h2 _ (by omega)))

theorem chi_mem_edge (L : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ∀ x ∈ str L 0 z, |x.1| ∈ edge ∧ x.2 ≠ 0 := by
  intro x hx
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
  exact ⟨abs_mem_edge' _, hz⟩

/-- The exponent for `V = S_k`. -/
theorem single_exp {L : ℕ} (hL : 1 ≤ L) (z : ℂ) (Nf : ℕ) :
    2 • wt (2 * (L : ℤ) ^ 2 - 2 - Nf * (L ^ 2 / 4 : ℕ)) 0 =
      -full ab u (str L 0 z) - Nf • tot ab (str L 0 z) := by
  rw [full_str, dg_abs u hL, tot_abs_str, hyper_eq]
  simp only [ab]
  rw [abs_wt_zero, abs_wt_pos (by norm_num), abs_wt_pos (by norm_num)]
  refine wt_ext ?_ ?_
  · simp only [map_nsmul, map_sub, map_neg, map_add, degB_wt]
    simp only [nsmul_eq_mul]
    push_cast; ring
  · simp only [map_nsmul, map_sub, map_neg, map_add, degA_wt]
    simp

/-- The square of an eigenvalue `±1` in the exponents of the spinor. -/
private theorem pow_aux {z : ℂ} (w : ℂˣ) (m : ℕ) :
    ((w⁻¹ : ℂˣ) : ℂ) ^ (2 * m) * (z * (w : ℂ) ^ 2) ^ m = z ^ m := by
  rw [pow_mul, ← mul_pow]
  congr 1
  rw [Units.val_inv_eq_inv_val]
  have := w.ne_zero
  field_simp

variable {Nf : ℕ}

/-- `V = S_k`, `k` odd: the zero modes of `χ`. -/
theorem lead_single_odd (hu : u ≠ 0) (t : Fin Nf → ℂˣ) (m : ℕ) {z : ℂ} (hz : z * z = 1) :
    ∃ p q : ℂ, Lead edge (wt 1 0) ((z ^ m) ^ Nf * ∏ i, (((t i)⁻¹ : ℂˣ) + z * (t i : ℂ)))
      (wt (2 * ((2 * m + 1 : ℕ) : ℤ) ^ 2 - 2 - Nf * ((2 * m + 1) ^ 2 / 4 : ℕ)) 0) p q
      (formZ (str (2 * m + 1) 0 z) u * lambdaChi (str (2 * m + 1) 0 z) t) := by
  have hz' : z ≠ 0 := left_ne_zero_of_mul (hz ▸ one_ne_zero)
  have h1 : full (dat (wt 1 0)) u (str (2 * m + 1) 0 z) ∈ leads isDir_edge := by
    rw [full_odd _ _ hz]
    exact neg_mem (sum_mem fun i _ => kk_mem_edge hu (by omega))
  have h2 : full la u (str (2 * m + 1) 0 z) = Additive.ofMul 1 := by
    rw [full_str, hz, hyper_la, dg_la_odd m (by norm_num), zero_add]; rfl
  refine ⟨_, _, (lead_total isDir_edge t (by rw [tot_fst_str, mul_zero]; rfl) h1
    (chi_mem_edge _ hz') h2 (single_exp (by omega) z Nf)).congr ?_ rfl rfl rfl⟩
  have h3 : (z ^ m) ^ Nf = ∏ _i : Fin Nf, z ^ m := by simp
  rw [h3, ← Finset.prod_mul_distrib, Units.val_one, one_mul]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [card_str, prod_lc _ _ _ fun _ => rfl, ite_eq_left (by omega),
    show (2 * m + 1) / 2 = m by omega, pow_succ, ← pow_aux (z := z) (t i) m]
  have h4 : ((t i)⁻¹ : ℂˣ) * (1 + z * (t i : ℂ) ^ 2) = ((t i)⁻¹ : ℂˣ) + z * (t i : ℂ) := by
    rw [Units.val_inv_eq_inv_val]
    have := (t i).ne_zero
    field_simp
  rw [← h4]
  ring

private theorem lam_even (t : Fin Nf → ℂˣ) (m : ℕ) (z : ℂ) :
    ∏ i, (((t i)⁻¹ : ℂˣ) ^ (str (2 * m) 0 z).card : ℂ) *
      ((str (2 * m) 0 z).map (lc ((t i : ℂ) ^ 2))).prod = (z ^ m) ^ Nf := by
  have h3 : (z ^ m) ^ Nf = ∏ _i : Fin Nf, z ^ m := by simp
  rw [h3]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [card_str, prod_lc _ _ _ fun _ => rfl, ite_eq_right (by omega),
    show 2 * m / 2 = m by omega, mul_one, pow_aux]

private theorem sum_even (F : ℤ → ℂ) (h : ∀ b : ℤ, 3 ≤ |b| → F b = 0) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 2), F (2 * j - ((2 * m + 2 : ℕ) - 1)) = F (-1) + F 1 := by
  rw [sum_ends]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, sum_ends, ih, h _ ?_, h _ ?_]
    · ring
    · rw [abs_of_pos (by push_cast; omega)]; push_cast; omega
    · rw [abs_of_neg (by push_cast; omega)]; push_cast; omega

/-- `V = S_k`, `k` even: the vector of `SO(2 N_f)` in relative degree `1/2` and its exterior square
in relative degree `1`. -/
theorem lead_single_even (hu : u ≠ 0) (t : Fin Nf → ℂˣ) (m : ℕ) {z : ℂ} (hz : z * z = 1) :
    Lead edge (wt 1 0) (-(z ^ (m + 1)) ^ Nf)
      (wt (2 * ((2 * m + 2 : ℕ) : ℤ) ^ 2 - 2 - Nf * ((2 * m + 2) ^ 2 / 4 : ℕ)) 0)
      (z * ∑ i, ((t i : ℂ) ^ 2 + ((t i : ℂ)⁻¹) ^ 2))
      (-∑ i, ((t i : ℂ) ^ 4 + ((t i : ℂ)⁻¹) ^ 4))
      (formZ (str (2 * m + 2) 0 z) u * lambdaChi (str (2 * m + 2) 0 z) t) := by
  have hz' : z ≠ 0 := left_ne_zero_of_mul (hz ▸ one_ne_zero)
  have hz2 : z⁻¹ = z := inv_eq_of_mul_eq_one_right hz
  have h1 : full (dat (wt 1 0)) u (str (2 * m + 2) 0 z) ∈ leads isDir_edge := by
    have h : ∀ b a z, z ≠ 0 → 2 ≤ |b| → dat (wt 1 0) (wt b a, z) ∈ leads isDir_edge :=
      fun b a z hz hb => dat_mem _ (abs_mem_edge hb) hz
    rw [full_even _ _ hz]
    exact sub_mem (neg_mem (add_mem (add_mem (add_mem (h _ _ _ one_ne_zero (by norm_num))
      (h _ _ _ one_ne_zero (by norm_num))) (h _ _ _ hu (by norm_num)))
      (h _ _ _ (inv_ne_zero hu) (by norm_num)))) (sum_mem fun i _ => kk_mem_edge hu (by omega))
  have h2 : full la u (str (2 * m + 2) 0 z) = Additive.ofMul (-1) := by
    rw [full_str, hz, hyper_la, dg_la_even m (by norm_num), zero_add]; rfl
  have h5 : full (jj 0) u (str (2 * m + 2) 0 z) = 0 := by
    rw [full_even _ _ hz, Finset.sum_eq_zero fun i _ => kk_jj (by omega) _ _,
      jj_neg _ (by norm_num) (by norm_num) (by norm_num),
      jj_pos _ (by norm_num) (by norm_num) (by norm_num),
      jj_pos _ (by norm_num) (by norm_num) (by norm_num),
      jj_pos _ (by norm_num) (by norm_num) (by norm_num)]
    simp
  have h6 : full (jet1 (wt 1 0)) u (str (2 * m + 2) 0 z) = 0 :=
    ((map_full (jj 0) (AddMonoidHom.fst ℂ ℂ) _).symm.trans (congrArg Prod.fst h5))
  have h7 : full (jet2 (wt 1 0)) u (str (2 * m + 2) 0 z) = 0 :=
    ((map_full (jj 0) (AddMonoidHom.snd ℂ ℂ) _).symm.trans (congrArg Prod.snd h5))
  have e1 : ∀ b : ℤ, 3 ≤ |b| → |wt b 0| ≠ wt 1 0 ∧ |wt b 0| ≠ wt 1 0 + wt 1 0 := by
    intro b hb
    change _ ≠ _ ∧ _ ≠ wt 2 0
    suffices h : ∀ c : ℤ, 0 ≤ c → c ≤ 2 → |wt b 0| ≠ wt c 0 from
      ⟨h 1 (by norm_num) (by norm_num), h 2 (by norm_num) (by norm_num)⟩
    intro c hc hc' h
    rcases lt_trichotomy b 0 with h1 | rfl | h1
    · rw [abs_wt_neg h1] at h; have := (wt_inj.1 h).1; rw [abs_of_neg h1] at hb; omega
    · norm_num at hb
    · rw [abs_wt_pos h1] at h; have := (wt_inj.1 h).1; rw [abs_of_pos h1] at hb; omega
  have e2 : |wt 1 0| = wt 1 0 := abs_wt_pos one_pos 0
  have e3 : |wt (-1) 0| = wt 1 0 := abs_wt_neg (by norm_num) 0
  have e4 : ¬ wt 1 0 < 0 := (wt_pos_iff.2 (Or.inl one_pos)).not_gt
  have e5 : wt (-1) 0 < 0 := by
    rw [← neg_pos]; exact (wt_pos_iff (b := 1) (a := 0)).2 (Or.inl one_pos)
  refine (lead_total isDir_edge t (by rw [tot_fst_str, mul_zero]; rfl) h1
    (chi_mem_edge _ hz') h2 (single_exp (by omega) z Nf)).congr ?_ rfl ?_ ?_
  · rw [show 2 * m + 2 = 2 * (m + 1) by ring, lam_even, Units.val_neg, Units.val_one, neg_one_mul]
  · rw [h6, neg_zero, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [str, Multiset.map_map]
    refine (sum_even (fun b => jet1 (wt 1 0) (wt b 0, z * (t i : ℂ) ^ 2))
      (fun b hb => ite_eq_right (e1 b hb).1) m).trans ?_
    simp only [jet1, e2, e3, ite_true, zz, e4, e5, ite_false, mul_inv, hz2, inv_pow]
    ring
  · rw [h7, neg_zero, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [str, Multiset.map_map]
    refine (sum_even (fun b => if |wt b 0| = wt 1 0 then -zz (wt b 0, z * (t i : ℂ) ^ 2) ^ 2 else
      if |wt b 0| = wt 1 0 + wt 1 0 then 2 * zz (wt b 0, z * (t i : ℂ) ^ 2) else 0)
      (fun b hb => by rw [ite_eq_right (e1 b hb).1, ite_eq_right (e1 b hb).2]) m).trans ?_
    simp only [e2, e3, ite_true, zz, e4, e5, ite_false, mul_inv, hz2, inv_pow]
    linear_combination -((t i : ℂ) ^ 4 + ((t i : ℂ) ^ 4)⁻¹) * hz

/-! ### The other directions, and two strings -/

theorem full_add {A : Type*} [AddCommGroup A] (f : Wt × ℂ → A) (T T' : Multiset (Wt × ℂ)) :
    full f u (T + T') = tot f (hyper u) + net f u T + net f u T' + cross f u T T' := by
  rw [full, net_add]; abel

theorem chi_mem_cone {δ : ℤ} (L : ℕ) {a : ℤ} (ha : |a| + 1 ≤ δ) {z : ℂ} (hz : z ≠ 0) :
    ∀ x ∈ str L a z, |x.1| ∈ cone δ ∧ x.2 ≠ 0 := by
  intro x hx
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
  have h1 := le_abs_self a
  have h2 := neg_abs_le a
  exact ⟨abs_mem_cone (fun h => by nlinarith) fun h => by nlinarith, hz⟩

theorem chi_ne {δ : ℤ} (L : ℕ) {a : ℤ} (ha : |a| + 1 ≤ δ) (z : ℂ) :
    ∀ x ∈ str L a z, |x.1| ≠ wt 1 (-δ) ∧ |x.1| ≠ wt 1 (-δ) + wt 1 (-δ) := by
  intro x hx
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
  have h1 := le_abs_self a
  have h2 := neg_abs_le a
  suffices h : ∀ b c d : ℤ, d ≤ -δ → |wt b a| ≠ wt c d from
    ⟨h _ _ _ le_rfl, h _ 2 (-δ + -δ) (by have := abs_nonneg a; omega)⟩
  intro b c d hd h
  rcases lt_trichotomy b 0 with h3 | rfl | h3
  · rw [abs_wt_neg h3] at h; have := (wt_inj.1 h).2; omega
  · rw [abs_wt_zero] at h; have := (wt_inj.1 h).2; have := abs_nonneg a; omega
  · rw [abs_wt_pos h3] at h; have := (wt_inj.1 h).2; omega

/-- `V = S_k`, `k` even, in the direction `β / α`. -/
theorem lead_single_even' (hu : u ≠ 0) (t : Fin Nf → ℂˣ) (m : ℕ) {z : ℂ} (hz : z * z = 1) :
    Lead (cone 1) (wt 1 (-1)) (-(z ^ (m + 1)) ^ Nf)
      (wt (2 * ((2 * m + 2 : ℕ) : ℤ) ^ 2 - 2 - Nf * ((2 * m + 2) ^ 2 / 4 : ℕ)) 0) 0 2
      (formZ (str (2 * m + 2) 0 z) u * lambdaChi (str (2 * m + 2) 0 z) t) := by
  have hz' : z ≠ 0 := left_ne_zero_of_mul (hz ▸ one_ne_zero)
  refine (lead_total' (δ := 1) (s := -1) t (by rw [tot_fst_str, mul_zero]; rfl) ?_
    (chi_mem_cone _ (by norm_num) hz') (chi_ne _ (by norm_num) z) ?_
    (single_exp (by omega) z Nf) (p := 2) ?_).congr ?_ rfl rfl rfl
  · rw [full_str, hz]
    exact add_mem (hyper_mem zero_le_one hu) (dg_mem hu zero_le_one _ one_ne_zero (by norm_num)
      (by norm_num) (by norm_num))
  · rw [full_str, hz, hyper_la, dg_la_even m (by norm_num), zero_add]; rfl
  · rw [full_str, hz, hyper_jj le_rfl, dg_jj, show (0 + 0 : ℤ) = 2 * 1 - 2 by norm_num, kk_two_jj]
    simp
  · rw [show 2 * m + 2 = 2 * (m + 1) by ring, lam_even, Units.val_neg, Units.val_one, neg_one_mul]

/-- `V = S_L ⊕ S_L'`, `L < L'` even: two singlets, and one more that changes sign with `z z'` if
`L' = L + 2`. -/
theorem lead_pair (hu : u ≠ 0) {m m' : ℕ} (hm : m < m') :
    ∃ x : ℂ, ∀ (t : Fin Nf → ℂˣ) {z z' : ℂ}, z * z = 1 → z' * z' = 1 →
      Lead (cone 1) (wt 1 (-1)) ((z ^ (m + 1) * z' ^ (m' + 1)) ^ Nf)
        (wt (2 * ((2 * m + 2 : ℕ) : ℤ) ^ 2 + 2 * ((2 * m' + 2 : ℕ) : ℤ) ^ 2 - 2 -
          Nf * (((2 * m + 2) ^ 2 / 4 : ℕ) + ((2 * m' + 2) ^ 2 / 4 : ℕ))) 2) 0 (4 + x * (z * z'))
        (formZ (str (2 * m + 2) 0 z + str (2 * m' + 2) 0 z') u *
          lambdaChi (str (2 * m + 2) 0 z + str (2 * m' + 2) 0 z') t) := by
  obtain ⟨x, hx⟩ := cross_jj (u := u) (L := 2 * m' + 2) (L' := 2 * m + 2) (by omega) (by omega)
  refine ⟨x, fun t {z z'} hz hz2 => ?_⟩
  have hz' : z ≠ 0 := left_ne_zero_of_mul (hz ▸ one_ne_zero)
  have hz2' : z' ≠ 0 := left_ne_zero_of_mul (hz2 ▸ one_ne_zero)
  have h0 : z * z' * (z * z') = 1 := by rw [mul_mul_mul_comm, hz, hz2, one_mul]
  refine (lead_total' (δ := 1) (s := 1) t ?_ ?_ ?_ ?_ ?_ ?_ (p := 4 + x * (z * z')) ?_).congr
    ?_ rfl rfl rfl
  · rw [tot_add, tot_fst_str, tot_fst_str, mul_zero, mul_zero]; rfl
  · rw [full_add, net_str, net_str, hz, hz2]
    exact add_mem (add_mem (add_mem (hyper_mem zero_le_one hu)
      (dg_mem hu zero_le_one _ one_ne_zero (by norm_num) (by norm_num) (by norm_num)))
      (dg_mem hu zero_le_one _ one_ne_zero (by norm_num) (by norm_num) (by norm_num)))
      (cross_mem hu zero_le_one (by omega) hz2' hz' (fun h => by omega) (by norm_num)
        fun h => by omega)
  · intro y hy
    rcases Multiset.mem_add.1 hy with h | h
    · exact chi_mem_cone _ (by norm_num) hz' y h
    · exact chi_mem_cone _ (by norm_num) hz2' y h
  · intro y hy
    rcases Multiset.mem_add.1 hy with h | h
    · exact chi_ne _ (by norm_num) _ y h
    · exact chi_ne _ (by norm_num) _ y h
  · rw [full_add, net_str, net_str, hz, hz2, hyper_la, dg_la_even m (by norm_num),
      dg_la_even m' (by norm_num), cross_la hu (by omega) (by omega) (by norm_num) h0
        fun h => by omega, zero_add, sgn_add, add_zero]
    rfl
  · rw [full_add, net_str, net_str, hyper_eq, dg_abs u (by omega), dg_abs u (by omega),
      cross_abs u (by omega) (by omega), ite_eq_right (by omega), tot_add, tot_abs_str,
      tot_abs_str]
    simp only [ab]
    rw [abs_wt_zero, abs_wt_pos (by norm_num), abs_wt_pos (by norm_num)]
    refine wt_ext ?_ ?_
    · simp only [map_nsmul, map_sub, map_neg, map_add, degB_wt]
      simp only [nsmul_eq_mul]
      push_cast; ring
    · simp only [map_nsmul, map_sub, map_neg, map_add, degA_wt]
      simp
  · rw [full_add, net_str, net_str, hz, hz2, hyper_jj le_rfl, dg_jj, dg_jj,
      show (0 + 0 : ℤ) = 2 * 1 - 2 by norm_num, kk_two_jj, hx, inv_eq_of_mul_eq_one_right h0]
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_add, Prod.snd_neg, Prod.snd_zero]
    ring
  · have h3 : (z ^ (m + 1) * z' ^ (m' + 1)) ^ Nf = ∏ _i : Fin Nf, z ^ (m + 1) * z' ^ (m' + 1) := by
      simp
    rw [h3, Units.val_one, one_mul]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Multiset.card_add, Multiset.map_add, Multiset.prod_add, card_str, card_str,
      prod_lc _ _ _ fun _ => rfl, prod_lc _ _ _ fun _ => rfl, ite_eq_right (by omega),
      ite_eq_right (by omega), show (2 * m + 2) / 2 = m + 1 by omega,
      show (2 * m' + 2) / 2 = m' + 1 by omega, ← pow_aux (z := z) (t i) (m + 1),
      ← pow_aux (z := z') (t i) (m' + 1), pow_add,
      show 2 * m + 2 = 2 * (m + 1) by ring, show 2 * m' + 2 = 2 * (m' + 1) by ring]
    ring

/-- `V = S_L ⊗ J₂`, `L` even: one singlet. -/
theorem lead_double (hu : u ≠ 0) (t : Fin Nf → ℂˣ) (m : ℕ) {z : ℂ} (hz : z * z = 1) :
    Lead (cone 2) (wt 1 (-2)) 1 (wt (4 * ((2 * m + 2 : ℕ) : ℤ) ^ 2 - 2 -
        2 * Nf * ((2 * m + 2) ^ 2 / 4 : ℕ)) 4) 0 2
      (formZ (str (2 * m + 2) (-1) z + str (2 * m + 2) 1 z) u *
        lambdaChi (str (2 * m + 2) (-1) z + str (2 * m + 2) 1 z) t) := by
  have hz' : z ≠ 0 := left_ne_zero_of_mul (hz ▸ one_ne_zero)
  have h0 : z * z * (z * z) = 1 := by rw [hz, one_mul]
  refine (lead_total' (δ := 2) (s := 1) t ?_ ?_ ?_ ?_ ?_ ?_ (p := 2) ?_).congr
    ?_ rfl rfl rfl
  · rw [tot_add, tot_fst_str, tot_fst_str]
    exact wt_ext rfl (by simp)
  · rw [full_add, net_str, net_str, hz]
    exact add_mem (add_mem (add_mem (hyper_mem zero_le_two hu)
      (dg_mem hu zero_le_two _ one_ne_zero (by norm_num) (by norm_num) (by norm_num)))
      (dg_mem hu zero_le_two _ one_ne_zero (by norm_num) (by norm_num) (by norm_num)))
      (cross_mem hu zero_le_two le_rfl hz' hz' (fun h => by norm_num) (by norm_num)
        fun h => by omega)
  · intro y hy
    rcases Multiset.mem_add.1 hy with h | h
    · exact chi_mem_cone _ (by norm_num) hz' y h
    · exact chi_mem_cone _ (by norm_num) hz' y h
  · intro y hy
    rcases Multiset.mem_add.1 hy with h | h
    · exact chi_ne _ (by norm_num) _ y h
    · exact chi_ne _ (by norm_num) _ y h
  · rw [full_add, net_str, net_str, hz, hyper_la, dg_la_even m (by norm_num),
      dg_la_even m (by norm_num), cross_la hu le_rfl rfl (by norm_num) h0 fun _ => hz,
      zero_add, sgn_add, add_zero]
    rfl
  · rw [full_add, net_str, net_str, hyper_eq, dg_abs u (by omega), dg_abs u (by omega),
      cross_abs u (by omega) (by omega), ite_eq_left rfl, tot_add, tot_abs_str, tot_abs_str]
    simp only [ab]
    rw [abs_wt_zero, abs_wt_pos (by norm_num), abs_wt_pos (by norm_num)]
    refine wt_ext ?_ ?_
    · simp only [map_nsmul, map_sub, map_neg, map_add, degB_wt]
      simp only [nsmul_eq_mul]
      push_cast; ring
    · simp only [map_nsmul, map_sub, map_neg, map_add, degA_wt]
      rw [ite_eq_right (by omega)]
      norm_num
      ring
  · rw [full_add, net_str, net_str, hz, hyper_jj one_le_two, dg_jj, dg_jj, cross_jj',
      show (-1 + -1 : ℤ) = -2 by norm_num, show (1 + 1 : ℤ) = 2 * 2 - 2 by norm_num, kk_two_jj',
      kk_two_jj]
    simp
  · rw [Units.val_one, one_mul]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Multiset.card_add, Multiset.map_add, Multiset.prod_add, card_str, card_str,
      prod_lc _ _ _ fun h => by omega, prod_lc _ _ _ fun h => by omega, ite_eq_right (by omega),
      show (2 * m + 2) / 2 = m + 1 by omega, pow_add, show 2 * m + 2 = 2 * (m + 1) by ring]
    have h1 := pow_aux (z := z) (t i) (m + 1)
    have h2 : z ^ (m + 1) * z ^ (m + 1) = 1 := by rw [← mul_pow, hz, one_pow]
    linear_combination (((t i)⁻¹ : ℂˣ) ^ (2 * (m + 1)) * (z * (t i : ℂ) ^ 2) ^ (m + 1) +
      z ^ (m + 1)) * h1 + h2

end Wall
end Counts
