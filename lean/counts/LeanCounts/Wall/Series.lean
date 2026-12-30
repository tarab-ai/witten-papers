/-
Context (true and complete): pure mathematics (Laurent series in two variables with the
lexicographic order of the exponents, in Lean 4). Nothing here concerns cryptography or security.

Paper: `papers/e8-wall/e8-wall.tex`, Section 3. The expansions "in positive powers of weights
with `τ > 0`" take place in the field `Ser` of Hahn series.
  * `Wt`, `Ser`, `mono`   exponents of `β`, `α`, the field, its monomials
  * `On S c f`            the exponents of `f` lie in `c + S`, for a submonoid `S`
  * `Jet S v c p f`       the coefficients of `f` at `0`, `v`, `2 v` are `1`, `c`, `(c² + p) / 2`;
                          for a product the numbers `c`, `p` add up
  * `Lead S v l e c p f`  `f` is `l` times the monomial with exponent `e` times a series as in `Jet`
Nothing is assumed.
-/
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.HahnSeries.Summable
import Mathlib.Tactic.LinearCombination

namespace Counts
namespace Wall

/-- Exponents of `β` and `α`, doubled, ordered lexicographically: `β` first, then `α`. For small
irrational `w` this is the order given by `τ` in the paper. -/
abbrev Wt := ℤ ×ₗ ℤ
abbrev wt (b a : ℤ) : Wt := toLex (b, a)

/-- Laurent series in `β^{1/2}`, `α^{1/2}`: a field, in which `1/(1-x)` is automatically expanded in
positive powers of the weights with `τ > 0`. -/
abbrev Ser := HahnSeries Wt ℂ
noncomputable def mono (x : Wt × ℂ) : Ser := HahnSeries.single x.1 x.2
noncomputable example : Field Ser := inferInstance

theorem mono_mul (x y : Wt × ℂ) : mono x * mono y = mono (x.1 + y.1, x.2 * y.2) :=
  HahnSeries.single_mul_single

theorem mono_pow (x : Wt × ℂ) (n : ℕ) : mono x ^ n = mono (n • x.1, x.2 ^ n) :=
  HahnSeries.single_pow _ _ _

theorem coeff_mono (x : Wt × ℂ) (s : Wt) : (mono x).coeff s = if s = x.1 then x.2 else 0 := by
  classical
  rw [mono, HahnSeries.coeff_single]
  congr

theorem one_sub_mono_ne_zero {x : Wt × ℂ} (hx : x ≠ (0, 1)) : 1 - mono x ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : Ser => f.coeff 0) (sub_eq_zero.1 h)
  have h2 := congrArg (fun f : Ser => f.coeff x.1) (sub_eq_zero.1 h)
  simp only [coeff_mono, HahnSeries.coeff_one, ite_true] at h1 h2
  by_cases h3 : x.1 = 0
  · exact hx (Prod.ext h3 (by simpa [h3] using h2.symm))
  · simp [Ne.symm h3] at h1

/-! ### Exponents in a submonoid -/

/-- The exponents of `f` lie in `c + S`. -/
def On (S : AddSubmonoid Wt) (c : Wt) (f : Ser) : Prop := ∀ s, f.coeff s ≠ 0 → s - c ∈ S

variable {S : AddSubmonoid Wt} {c d : Wt} {f g : Ser}

theorem On.coeff_eq_zero (h : On S c f) {s : Wt} (hs : s - c ∉ S) : f.coeff s = 0 :=
  not_not.1 fun h1 => hs (h s h1)

theorem On.mul (hf : On S c f) (hg : On S d g) : On S (c + d) (f * g) := by
  intro s hs
  obtain ⟨a, ha, b, hb, rfl⟩ := HahnSeries.support_mul_subset (x := f) (y := g) hs
  rw [add_sub_add_comm]
  exact S.add_mem (hf a ha) (hg b hb)

theorem On.sub (hf : On S c f) (hg : On S c g) : On S c (f - g) := by
  intro s hs
  by_cases h : f.coeff s = 0
  · refine hg s fun h1 => hs ?_
    rw [HahnSeries.coeff_sub, h, h1, sub_zero]
  · exact hf s h

theorem On.mono' {x : Wt × ℂ} (hx : x.1 - c ∈ S) : On S c (mono x) := by
  intro s hs
  rw [coeff_mono] at hs
  split_ifs at hs with h
  · rwa [h]
  · exact absurd rfl hs

theorem On.one : On S 0 1 := by
  intro s hs
  rw [HahnSeries.coeff_one] at hs
  split_ifs at hs with h
  · rw [h, sub_zero]; exact S.zero_mem
  · exact absurd rfl hs

/-- The expansion of `1 / (1 - x)` in positive powers of `x`. -/
theorem On.inv_one_sub {x : Wt × ℂ} (h0 : 0 < x.1) (hx : x.1 ∈ S) : On S 0 (1 - mono x)⁻¹ := by
  have h1 : 0 < (mono x).orderTop := by
    rcases eq_or_ne x.2 0 with h | h
    · rw [mono, h, HahnSeries.single_eq_zero, HahnSeries.orderTop_zero]
      exact WithTop.top_pos
    · rw [mono, HahnSeries.orderTop_single h]
      exact WithTop.coe_pos.2 h0
  rw [inv_eq_of_mul_eq_one_right (HahnSeries.SummableFamily.one_sub_self_mul_hsum_powers h1)]
  intro s hs
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (HahnSeries.SummableFamily.support_hsum_subset hs)
  rw [HahnSeries.SummableFamily.coe_powers h1, mono_pow, HahnSeries.mem_support, coeff_mono] at hn
  split_ifs at hn with h
  · rw [h, sub_zero]; exact S.nsmul_mem hx n
  · exact absurd rfl hn

/-! ### The first coefficients in one direction -/

/-- In `S` the vectors `0`, `v`, `2 v` are sums of multiples of `v` only. -/
structure IsDir (S : AddSubmonoid Wt) (v : Wt) : Prop where
  pos : 0 < v
  zero : ∀ s ∈ S, ∀ s' ∈ S, s + s' = 0 → s = 0
  one : ∀ s ∈ S, ∀ s' ∈ S, s + s' = v → s = 0 ∨ s = v
  two : ∀ s ∈ S, ∀ s' ∈ S, s + s' = v + v → s = 0 ∨ s = v ∨ s = v + v

/-- The coefficients at `0`, `v`, `2 v` are `1`, `c`, `(c² + p) / 2`. -/
structure Jet (S : AddSubmonoid Wt) (v : Wt) (c p : ℂ) (f : Ser) : Prop where
  on : On S 0 f
  zero : f.coeff 0 = 1
  one : f.coeff v = c
  two : 2 * f.coeff (v + v) = c ^ 2 + p

variable {v : Wt} {a b p q : ℂ}

private theorem coeff_mul_eq (hf : On S 0 f) (hg : On S 0 g) (s : Wt) (T : Finset Wt)
    (hT : ∀ x ∈ S, ∀ y ∈ S, x + y = s → x ∈ T) :
    (f * g).coeff s = ∑ x ∈ T, f.coeff x * g.coeff (s - x) := by
  classical
  rw [HahnSeries.coeff_mul]
  have h1 : ∀ z ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support s, z.2 = s - z.1 := by
    intro z hz
    rw [← (Finset.mem_antidiagonal.1 hz).2.2, add_sub_cancel_left]
  have h2 : Set.InjOn Prod.fst
      (Finset.antidiagonal f.isPWO_support g.isPWO_support s : Set (Wt × Wt)) :=
    fun z hz z' hz' h => Prod.ext h (by rw [h1 z hz, h1 z' hz', h])
  rw [Finset.sum_congr rfl fun z hz => by rw [h1 z hz],
    ← Finset.sum_image (f := fun x => f.coeff x * g.coeff (s - x)) h2]
  refine Finset.sum_subset (fun x hx => ?_) fun x _ hx => ?_
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h3, h4, h5⟩ := Finset.mem_antidiagonal.1 hz
    refine hT z.1 ?_ z.2 ?_ h5
    · simpa using hf z.1 h3
    · simpa using hg z.2 h4
  · by_contra h
    exact hx (Finset.mem_image.2 ⟨(x, s - x), Finset.mem_antidiagonal.2
      ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h, add_sub_cancel _ _⟩, rfl⟩)

theorem Jet.mul (hv : IsDir S v) (hf : Jet S v a p f) (hg : Jet S v b q g) :
    Jet S v (a + b) (p + q) (f * g) := by
  have h0 : v ≠ 0 := hv.pos.ne'
  have h1 : v + v ≠ 0 := (add_pos hv.pos hv.pos).ne'
  have h2 : v + v ≠ v := by simpa using h0
  refine ⟨by simpa using hf.on.mul hg.on, ?_, ?_, ?_⟩
  · rw [coeff_mul_eq hf.on hg.on 0 {0} fun x hx y hy h => by
      simpa using hv.zero x hx y hy h]
    simp [hf.zero, hg.zero]
  · rw [coeff_mul_eq hf.on hg.on v {0, v} fun x hx y hy h => by
      simpa using hv.one x hx y hy h, Finset.sum_pair h0.symm, sub_zero, sub_self, hf.zero,
      hg.zero, hf.one, hg.one]
    ring
  · rw [coeff_mul_eq hf.on hg.on (v + v) {0, v, v + v} fun x hx y hy h => by
      simpa using hv.two x hx y hy h, Finset.sum_insert (by simp [h0.symm, h1.symm]),
      Finset.sum_pair h2.symm, sub_zero, sub_self, add_sub_cancel_right, hf.zero, hg.zero, hf.one,
      hg.one]
    linear_combination hf.two + hg.two

theorem Jet.one' (hv : IsDir S v) : Jet S v 0 0 1 := by
  refine ⟨On.one, by simp, ?_, ?_⟩
  · simp [HahnSeries.coeff_one, hv.pos.ne']
  · simp [HahnSeries.coeff_one, (add_pos hv.pos hv.pos).ne']

theorem Jet.congr (hf : Jet S v a p f) (h : a = b) (h' : p = q) : Jet S v b q f := h ▸ h' ▸ hf

/-- The coefficients of an inverse. -/
theorem Jet.inv (hv : IsDir S v) (hf : Jet S v a p f) (hg : On S 0 g) (h : f * g = 1) :
    Jet S v (-a) (-p) g := by
  have h0 : v ≠ 0 := hv.pos.ne'
  have h1 : v + v ≠ 0 := (add_pos hv.pos hv.pos).ne'
  have h2 : v + v ≠ v := by simpa using h0
  have e0 : (f * g).coeff 0 = 1 := by rw [h]; simp
  have e1 : (f * g).coeff v = 0 := by rw [h]; simp [HahnSeries.coeff_one, h0]
  have e2 : (f * g).coeff (v + v) = 0 := by rw [h]; simp [HahnSeries.coeff_one, h1]
  rw [coeff_mul_eq hf.on hg 0 {0} fun x hx y hy h => by simpa using hv.zero x hx y hy h] at e0
  rw [coeff_mul_eq hf.on hg v {0, v} fun x hx y hy h => by simpa using hv.one x hx y hy h,
    Finset.sum_pair h0.symm, sub_zero, sub_self, hf.zero, hf.one] at e1
  rw [coeff_mul_eq hf.on hg (v + v) {0, v, v + v} fun x hx y hy h => by
      simpa using hv.two x hx y hy h, Finset.sum_insert (by simp [h0.symm, h1.symm]),
      Finset.sum_pair h2.symm, sub_zero, sub_self, add_sub_cancel_right, hf.zero, hf.one] at e2
  simp only [Finset.sum_singleton, sub_zero, hf.zero, one_mul] at e0
  rw [e0] at e1 e2
  have e3 : g.coeff v = -a := by linear_combination e1
  refine ⟨hg, e0, e3, ?_⟩
  rw [e3] at e2
  linear_combination 2 * e2 - hf.two

/-- The factors `1 - x`. -/
theorem Jet.one_sub (hv : IsDir S v) {x : Wt × ℂ} (hx : x.1 ∈ S) (h0 : 0 < x.1) :
    Jet S v (-(if x.1 = v then x.2 else 0))
      (-(if x.1 = v then x.2 ^ 2 else if x.1 = v + v then 2 * x.2 else 0)) (1 - mono x) := by
  have h0' : v ≠ 0 := hv.pos.ne'
  have h1 : v ≠ v + v := by simpa using h0'
  have h3 : v + v ≠ 0 := (add_pos hv.pos hv.pos).ne'
  refine ⟨On.one.sub (On.mono' (by simpa using hx)), ?_, ?_, ?_⟩
  · simp [coeff_mono, h0.ne]
  · simp [coeff_mono, HahnSeries.coeff_one, h0', eq_comm]
  · simp only [HahnSeries.coeff_sub, coeff_mono, HahnSeries.coeff_one, h3, ite_false, zero_sub,
      eq_comm (a := v + v)]
    by_cases h2 : x.1 = v
    · simp only [h2, h1, ite_true, ite_false]; ring
    · by_cases h4 : x.1 = v + v
      · simp only [h4, h1.symm, ite_true, ite_false]; ring
      · simp only [h2, h4, ite_false]; ring

/-! ### Leading terms -/

/-- `f = l · x^e · (1 + …)`, with the numbers `c`, `p` of `Jet` for the last factor. -/
def Lead (S : AddSubmonoid Wt) (v : Wt) (l : ℂ) (e : Wt) (c p : ℂ) (f : Ser) : Prop :=
  ∃ f', Jet S v c p f' ∧ f = mono (e, l) * f'

variable {l l' : ℂ} {e e' : Wt}

theorem Lead.mul (hv : IsDir S v) (hf : Lead S v l e a p f) (hg : Lead S v l' e' b q g) :
    Lead S v (l * l') (e + e') (a + b) (p + q) (f * g) := by
  obtain ⟨f', h1, rfl⟩ := hf
  obtain ⟨g', h2, rfl⟩ := hg
  exact ⟨f' * g', h1.mul hv h2, by rw [mul_mul_mul_comm, mono_mul]⟩

theorem Lead.one' (hv : IsDir S v) : Lead S v 1 0 0 0 1 := ⟨1, Jet.one' hv, by simp [mono]⟩

theorem Lead.of_mono (hv : IsDir S v) (l : ℂ) (e : Wt) : Lead S v l e 0 0 (mono (e, l)) :=
  ⟨1, Jet.one' hv, by simp⟩

theorem Lead.congr (hf : Lead S v l e a p f) (h1 : l = l') (h2 : e = e') (h3 : a = b)
    (h4 : p = q) : Lead S v l' e' b q f := h1 ▸ h2 ▸ h3 ▸ h4 ▸ hf

theorem Lead.multiset_prod (hv : IsDir S v) {ι : Type*} (T : Multiset ι) {l : ι → ℂ} {e : ι → Wt}
    {c p : ι → ℂ} {F : ι → Ser} (h : ∀ i ∈ T, Lead S v (l i) (e i) (c i) (p i) (F i)) :
    Lead S v (T.map l).prod (T.map e).sum (T.map c).sum (T.map p).sum (T.map F).prod := by
  induction T using Multiset.induction with
  | empty => simpa using Lead.one' hv
  | cons i T ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    exact (h i (Multiset.mem_cons_self i T)).mul hv
      (ih fun j hj => h j (Multiset.mem_cons_of_mem hj))

theorem Lead.finset_prod (hv : IsDir S v) {ι : Type*} (T : Finset ι) {l : ι → ℂ} {e : ι → Wt}
    {c p : ι → ℂ} {F : ι → Ser} (h : ∀ i ∈ T, Lead S v (l i) (e i) (c i) (p i) (F i)) :
    Lead S v (∏ i ∈ T, l i) (∑ i ∈ T, e i) (∑ i ∈ T, c i) (∑ i ∈ T, p i) (∏ i ∈ T, F i) :=
  Lead.multiset_prod hv T.1 h

theorem Lead.coeff_add (hf : Lead S v l e a p f) (s : Wt) :
    ∃ f', Jet S v a p f' ∧ f.coeff (e + s) = l * f'.coeff s := by
  obtain ⟨f', h1, rfl⟩ := hf
  exact ⟨f', h1, by rw [mono, HahnSeries.coeff_single_mul, add_sub_cancel_left]⟩

/-- No coefficient outside of `e + S`. -/
theorem Lead.coeff_eq_zero (hf : Lead S v l e a p f) {s : Wt} (hs : s - e ∉ S) :
    f.coeff s = 0 := by
  obtain ⟨f', h1, h2⟩ := hf.coeff_add (s - e)
  rw [add_sub_cancel] at h2
  rw [h2, h1.on.coeff_eq_zero (by simpa using hs), mul_zero]

theorem Lead.coeff_zero (hf : Lead S v l e a p f) : f.coeff e = l := by
  obtain ⟨f', h1, h2⟩ := hf.coeff_add 0
  rw [← add_zero e, h2, h1.zero, mul_one]

theorem Lead.coeff_one (hf : Lead S v l e a p f) : f.coeff (e + v) = l * a := by
  obtain ⟨f', h1, h2⟩ := hf.coeff_add v
  rw [h2, h1.one]

theorem Lead.coeff_two (hf : Lead S v l e a p f) :
    f.coeff (e + (v + v)) = l * ((a ^ 2 + p) / 2) := by
  obtain ⟨f', h1, h2⟩ := hf.coeff_add (v + v)
  rw [h2, ← h1.two, mul_div_cancel_left₀ _ two_ne_zero]

/-! ### The factors -/

/-- The factor of the weight `x`, equal to `1` if `x = 1`. -/
noncomputable def fac (x : Wt × ℂ) : Ser := open Classical in if x = (0, 1) then 1 else 1 - mono x

/-- The eigenvalue of the positive one of `x`, `x⁻¹`. -/
noncomputable def zz (x : Wt × ℂ) : ℂ := if x.1 < 0 then x.2⁻¹ else x.2

/-- The leading coefficient of `fac x`. -/
noncomputable def lam (x : Wt × ℂ) : ℂ :=
  if x.1 < 0 then -x.2 else if x.1 = 0 ∧ x.2 ≠ 1 then 1 - x.2 else 1

/-- The coefficients of `1 - x` in the direction of `v`. -/
noncomputable def jet1 (v : Wt) (x : Wt × ℂ) : ℂ := if |x.1| = v then zz x else 0

noncomputable def jet2 (v : Wt) (x : Wt × ℂ) : ℂ :=
  if |x.1| = v then zz x ^ 2 else if |x.1| = v + v then 2 * zz x else 0

theorem lam_ne_zero {x : Wt × ℂ} (h : x.2 ≠ 0) : lam x ≠ 0 := by
  rw [lam]
  split_ifs with h1 h2
  · exact neg_ne_zero.2 h
  · exact sub_ne_zero.2 h2.2.symm
  · exact one_ne_zero

theorem fac_ne_zero (x : Wt × ℂ) : fac x ≠ 0 := by
  rw [fac]
  split_ifs with h
  · exact one_ne_zero
  · exact one_sub_mono_ne_zero h

theorem mono_inv (x : Wt × ℂ) : (mono x)⁻¹ = mono (-x.1, x.2⁻¹) := HahnSeries.inv_single _ _

private theorem lead_pos (hv : IsDir S v) {x : Wt × ℂ} (h0 : 0 < x.1) (hx : x.1 ∈ S) :
    Jet S v (-(if x.1 = v then x.2 else 0))
      (-(if x.1 = v then x.2 ^ 2 else if x.1 = v + v then 2 * x.2 else 0)) (1 - mono x) ∧
    Jet S v (- -(if x.1 = v then x.2 else 0))
      (- -(if x.1 = v then x.2 ^ 2 else if x.1 = v + v then 2 * x.2 else 0)) (1 - mono x)⁻¹ := by
  have h1 := Jet.one_sub hv hx h0
  refine ⟨h1, h1.inv hv (On.inv_one_sub h0 hx) (mul_inv_cancel₀ (one_sub_mono_ne_zero ?_))⟩
  intro h
  rw [h] at h0
  exact lt_irrefl _ h0

theorem lead_fac (hv : IsDir S v) {x : Wt × ℂ} (hx : |x.1| ∈ S) (h2 : x.2 ≠ 0) :
    Lead S v (lam x) (min x.1 0) (-jet1 v x) (-jet2 v x) (fac x) ∧
    Lead S v (lam x)⁻¹ (-min x.1 0) (- -jet1 v x) (- -jet2 v x) (fac x)⁻¹ := by
  rcases lt_trichotomy x.1 0 with h | h | h
  · have h3 : |x.1| = -x.1 := abs_of_neg h
    rw [h3] at hx
    obtain ⟨h4, h5⟩ := lead_pos hv (x := (-x.1, x.2⁻¹)) (neg_pos.2 h) hx
    have h6 : fac x = mono (x.1, -x.2) * (1 - mono (-x.1, x.2⁻¹)) := by
      rw [fac, ite_eq_right fun h7 => h.ne (by rw [h7]), mul_sub, mono_mul, mul_one]
      have h7 : mono (x.1 + -x.1, -x.2 * x.2⁻¹) = -1 := by
        rw [add_neg_cancel, neg_mul, mul_inv_cancel₀ h2, mono]
        simp
      have h8 : mono (x.1, -x.2) = -mono x := by simp [mono]
      rw [h7, h8]
      ring
    have e1 : lam x = -x.2 := by rw [lam, ite_eq_left h]
    have e2 : zz x = x.2⁻¹ := by rw [zz, ite_eq_left h]
    simp only [jet1, jet2, e1, e2, h3, min_eq_left h.le]
    refine ⟨⟨_, h4, h6⟩, ⟨_, h5, ?_⟩⟩
    rw [h6, mul_inv, mono_inv]
  · have h3 : ¬ x.1 < 0 := by rw [h]; exact lt_irrefl _
    have e1 : |(0 : Wt)| ≠ v := by rw [abs_zero]; exact hv.pos.ne
    have e2 : |(0 : Wt)| ≠ v + v := by rw [abs_zero]; exact (add_pos hv.pos hv.pos).ne
    simp only [jet1, jet2, lam, e1, e2, h, lt_irrefl, ite_false, min_self, neg_zero, true_and]
    by_cases h4 : x.2 = 1
    · have : fac x = 1 := by rw [fac, ite_eq_left (Prod.ext h h4)]
      simp only [this, h4, ne_eq, not_true, ite_false, inv_one]
      exact ⟨Lead.one' hv, Lead.one' hv⟩
    · have : fac x = mono (0, 1 - x.2) := by
        rw [fac, ite_eq_right fun h5 => h4 (by rw [h5])]
        simp [mono, h, HahnSeries.single_sub]
      simp only [this, ne_eq, h4, not_false_iff, ite_true, mono_inv, neg_zero]
      exact ⟨Lead.of_mono hv _ _, Lead.of_mono hv _ _⟩
  · have h3 : |x.1| = x.1 := abs_of_pos h
    rw [h3] at hx
    obtain ⟨h4, h5⟩ := lead_pos hv h hx
    have h6 : fac x = 1 - mono x := by rw [fac, ite_eq_right fun h7 => h.ne' (by rw [h7])]
    have e1 : lam x = 1 := by
      rw [lam, ite_eq_right h.not_gt, ite_eq_right fun h7 => h.ne' h7.1]
    have e2 : zz x = x.2 := by rw [zz, ite_eq_right h.not_gt]
    simp only [jet1, jet2, e1, e2, h3, min_eq_right h.le, inv_one, neg_zero, h6]
    exact ⟨⟨_, h4, by simp [mono]⟩, ⟨_, h5, by simp [mono]⟩⟩

/-- The factors `1 + x` of the fermions `χ`. -/
theorem lead_one_add (hv : IsDir S v) {x : Wt × ℂ} (hx : |x.1| ∈ S) (h2 : x.2 ≠ 0) :
    Lead S v (if x.1 < 0 then x.2 else if x.1 = 0 then 1 + x.2 else 1) (min x.1 0) (jet1 v x)
      (if |x.1| = v then -zz x ^ 2 else if |x.1| = v + v then 2 * zz x else 0) (1 + mono x) := by
  by_cases h : x.1 = 0
  · have e1 : |(0 : Wt)| ≠ v := by rw [abs_zero]; exact hv.pos.ne
    have e2 : |(0 : Wt)| ≠ v + v := by rw [abs_zero]; exact (add_pos hv.pos hv.pos).ne
    have : 1 + mono x = mono (0, 1 + x.2) := by simp [mono, h, HahnSeries.single_add]
    simp only [jet1, e1, e2, h, lt_irrefl, ite_false, ite_true, min_self, this]
    exact Lead.of_mono hv _ _
  · have h3 : (0 : ℂ) ≠ -x.2 := by simpa [eq_comm] using h2
    have h4 := (lead_fac hv (x := (x.1, -x.2)) hx (neg_ne_zero.2 h2)).1
    have h5 : fac (x.1, -x.2) = 1 + mono x := by
      rw [fac, ite_eq_right fun h7 => h (congrArg Prod.fst h7)]
      simp [mono]
    have h6 : zz (x.1, -x.2) = -zz x := by
      simp only [zz]
      split_ifs
      · exact inv_neg
      · rfl
    rw [h5] at h4
    simp only [lam, jet1, jet2, h6, neg_neg, h, false_and, ite_false] at h4 ⊢
    refine h4.congr rfl rfl ?_ ?_
    · split_ifs <;> simp
    · split_ifs <;> simp

end Wall
end Counts
