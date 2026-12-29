-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesModel

/-!
# The order `0, F₁, 1, F₂, 2, …` of the vacua, and the fans of both half-planes

`F_k` is the upper vacuum `N - k`.  `pos m` is the place of the vacuum `m` in this order, counted from `0`:
`pos k = 2 k` for a lower vacuum, `pos (N - k) = 2 k - 1` for an upper one.

* `re_lt_iff`: this is the order of decreasing real parts.
* `isFan_pos_iff`: the fans of the positive half-plane are the sequences that pass to the right in this
  order and have lower vacua in the interior.
* `IsNegFan`, `isNegFan_pos_iff`: the fans of the negative half-plane pass to the left and have upper
  vacua in the interior.
-/

open Thimbles.Model
open scoped ComplexConjugate

namespace Thimbles.Rot

variable {N : ℕ} {θ : ℝ}

/-- `m` is a lower vacuum (`Thimbles.Model.im_neg_iff`: `Im z_m < 0`). -/
def Lower (m : Fin N) : Prop := 2 * (m : ℕ) < N

instance (m : Fin N) : Decidable (Lower m) := inferInstanceAs (Decidable (_ < _))

/-- The place of `m` in the order `0, F₁, 1, F₂, 2, …`. -/
def pos (m : Fin N) : ℕ := if 2 * (m : ℕ) < N then 2 * m else 2 * (N - m) - 1

lemma pos_lower {m : Fin N} (h : Lower m) : pos m = 2 * m := ite_eq_left h

lemma pos_upper (m : Fin N) {k : ℕ} (h1 : 1 ≤ k) (h2 : 2 * k ≤ N) (h : (m : ℕ) = N - k) :
    pos m = 2 * k - 1 := by
  unfold pos; split_ifs <;> omega

lemma pos_lt (m : Fin N) : pos m < N := by
  have := m.2
  unfold pos; split_ifs <;> omega

lemma pos_cases (m : Fin N) : (2 * (m : ℕ) < N ∧ pos m = 2 * m) ∨ (N ≤ 2 * (m : ℕ) ∧ pos m = 2 * (N - m) - 1) := by
  unfold pos; split_ifs with h
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨not_lt.mp h, rfl⟩

lemma pos_injective : Function.Injective (pos : Fin N → ℕ) := by
  intro a b h
  have := a.2
  have := b.2
  unfold pos at h
  ext
  split_ifs at h <;> omega

lemma lower_iff_even (m : Fin N) : Lower m ↔ Even (pos m) := by
  have := m.2
  unfold Lower pos
  rw [Nat.even_iff]
  split_ifs <;> omega

/-- The order as an equivalence. -/
noncomputable def posEquiv (N : ℕ) : Fin N ≃ Fin N :=
  Equiv.ofBijective (fun m => ⟨pos m, pos_lt m⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h => pos_injective (congrArg Fin.val h))

/-- The vacuum at the place `p`. -/
noncomputable def vacAt (p : Fin N) : Fin N := (posEquiv N).symm p

@[simp] lemma pos_vacAt (p : Fin N) : pos (vacAt p) = p :=
  congrArg Fin.val ((posEquiv N).apply_symm_apply p)

lemma step_iff_pos {i j : Fin N} : Step i j ↔ pos i < pos j := by
  have := i.2
  have := j.2
  unfold Step pos
  split_ifs <;> omega

/-- **The order `0, F₁, 1, F₂, 2, …` is the order of decreasing real parts.** -/
theorem re_lt_iff (hθ : SmallAngle θ N) {i j : Fin N} :
    (vac θ N j).re < (vac θ N i).re ↔ pos i < pos j := by
  rw [← step_iff_pos, ← re_pos_iff hθ, Complex.sub_re, sub_pos]

lemma up_iff_pos {m j : Fin N} : Up m j ↔ pos m < pos j ∧ Lower m := by
  have := m.2
  have := j.2
  unfold Up pos Lower
  split_ifs <;> omega

lemma between_iff_pos {i j m : Fin N} : Between i j m ↔ pos i < pos m ∧ pos m < pos j ∧ Lower m := by
  rw [Between, step_iff_pos, up_iff_pos]

lemma clockwise_lower {i m j : Fin N} (h1 : pos i < pos m) (h2 : pos m < pos j) :
    Clockwise (vac θ N i - vac θ N m) (vac θ N m - vac θ N j) ↔ Lower m := by
  rw [clockwise_iff_cyclic]
  have := i.2
  have := m.2
  have := j.2
  unfold pos at h1 h2
  unfold Lower
  split_ifs at h1 h2 <;> omega

lemma clockwise_upper {i m j : Fin N} (h1 : pos m < pos i) (h2 : pos j < pos m) :
    Clockwise (vac θ N i - vac θ N m) (vac θ N m - vac θ N j) ↔ ¬ Lower m := by
  rw [clockwise_iff_cyclic]
  have := i.2
  have := m.2
  have := j.2
  unfold pos at h1 h2
  unfold Lower
  split_ifs at h1 h2 <;> omega

/-! ### Sequences that pass in one direction -/

/-- The vacua of `i :: t` pass in the direction of increasing `f`, and those in the interior satisfy
`vis`. -/
def Mono (f : Fin N → ℤ) (vis : Fin N → Prop) (i : Fin N) (t : List (Fin N)) : Prop :=
  (i :: t).Pairwise (fun a b => f a < f b) ∧ ∀ m ∈ t.dropLast, vis m

lemma mono_nil (f : Fin N → ℤ) (vis : Fin N → Prop) (i : Fin N) : Mono f vis i [] := by simp [Mono]

lemma mono_cons_cons {f : Fin N → ℤ} {vis : Fin N → Prop} {i j k : Fin N} {t : List (Fin N)} :
    Mono f vis i (j :: k :: t) ↔ f i < f j ∧ vis j ∧ Mono f vis j (k :: t) := by
  have htr : IsTrans (Fin N) fun a b => f a < f b := ⟨fun _ _ _ => lt_trans⟩
  simp only [Mono, ← List.isChain_iff_pairwise, List.isChain_cons_cons, List.dropLast_cons_cons,
    List.mem_cons, forall_eq_or_imp]
  tauto

lemma mono_single {f : Fin N → ℤ} {vis : Fin N → Prop} {i j : Fin N} :
    Mono f vis i [j] ↔ f i < f j := by simp [Mono]

/-- **The fans of the positive half-plane** pass to the right in the order `0, F₁, 1, F₂, 2, …`, and their
interior vacua are lower. -/
theorem isFan_pos_iff (hθ : SmallAngle θ N) {i : Fin N} {t : List (Fin N)} :
    IsFan (vac θ N) i t ↔ Mono (fun m => (pos m : ℤ)) Lower i t := by
  induction t generalizing i with
  | nil => exact iff_of_true (isFan_nil _ _) (mono_nil _ _ _)
  | cons j t ih =>
    rcases t with _ | ⟨k, t⟩
    · rw [isFan_single, mono_single, re_pos_iff hθ, step_iff_pos, Nat.cast_lt]
    · rw [isFan_cons_cons, mono_cons_cons, ih, re_pos_iff hθ, step_iff_pos, Nat.cast_lt]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have h4 : pos j < pos k := by
          have := (List.pairwise_cons.mp h3.1).1 k (by simp); simp only at this; omega
        exact ⟨h1, (clockwise_lower h1 h4).mp h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        have h4 : pos j < pos k := by
          have := (List.pairwise_cons.mp h3.1).1 k (by simp); simp only at this; omega
        exact ⟨h1, (clockwise_lower h1 h4).mpr h2, h3⟩

/-! ### The negative half-plane -/

/-- `J = i :: t` is a **fan of the negative half-plane**: all `z_(j_k, j_(k+1))` have negative real part, and
the rays from the origin through them are ordered clockwise.  (In a half-plane two rays differ by an angle
less than `π`, so `Clockwise` is the order.) -/
structure IsNegFan {𝕍 : Type} (z : 𝕍 → ℂ) (i : 𝕍) (t : List 𝕍) : Prop where
  neg : ∀ e ∈ edges z i t, e.re < 0
  clockwise : (edges z i t).Pairwise Clockwise

lemma edges_neg {𝕍 : Type} (z : 𝕍 → ℂ) (i : 𝕍) (t : List 𝕍) :
    edges (fun k => -z k) i t = (edges z i t).map fun e => -e := by
  induction t generalizing i with
  | nil => rfl
  | cons j t ih => simp only [edges, List.map_cons, ih]; congr 1; ring

lemma clockwise_neg {u v : ℂ} : Clockwise (-u) (-v) ↔ Clockwise u v := by
  rw [clockwise_iff, clockwise_iff]; simp

/-- The rotation by `π` exchanges the half-planes: the fans of the negative half-plane are the fans of the
positive half-plane for the weights `-z`. -/
lemma isNegFan_iff {𝕍 : Type} {z : 𝕍 → ℂ} {i : 𝕍} {t : List 𝕍} :
    IsNegFan z i t ↔ IsFan (fun k => -z k) i t := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ∀ e ∈ edges (fun k => -z k) i t, 0 < e.re := by
      rw [edges_neg]
      intro e he
      obtain ⟨e, he', rfl⟩ := List.mem_map.mp he
      simpa using h1 e he'
    refine ⟨h3, ?_⟩
    have h4 : (edges (fun k => -z k) i t).Pairwise Clockwise := by
      rw [edges_neg, List.pairwise_map]
      exact h2.imp clockwise_neg.mpr
    exact h4.imp_of_mem fun ha hb h => (arg_lt_arg_iff (h3 _ ha) (h3 _ hb)).mpr h
  · rintro ⟨h1, h2⟩
    have h4 : (edges (fun k => -z k) i t).Pairwise Clockwise :=
      h2.imp_of_mem fun ha hb h => (arg_lt_arg_iff (h1 _ ha) (h1 _ hb)).mp h
    rw [edges_neg] at h1 h4
    refine ⟨fun e he => by simpa using h1 (-e) (List.mem_map_of_mem he), ?_⟩
    rw [List.pairwise_map] at h4
    exact h4.imp clockwise_neg.mp

/-- **The fans of the negative half-plane** pass to the left in the order `0, F₁, 1, F₂, 2, …`, and their
interior vacua are upper. -/
theorem isNegFan_pos_iff (hθ : SmallAngle θ N) {i : Fin N} {t : List (Fin N)} :
    IsNegFan (vac θ N) i t ↔ Mono (fun m => -(pos m : ℤ)) (fun m => ¬ Lower m) i t := by
  rw [isNegFan_iff]
  have hre : ∀ i j : Fin N, 0 < (-vac θ N i - -vac θ N j).re ↔ pos j < pos i := by
    intro i j
    rw [← step_iff_pos, ← re_pos_iff hθ, Complex.sub_re, Complex.sub_re, Complex.neg_re, Complex.neg_re]
    constructor <;> intro h <;> linarith
  have hc : ∀ i j k : Fin N, Clockwise (-vac θ N i - -vac θ N j) (-vac θ N j - -vac θ N k) ↔
      Clockwise (vac θ N i - vac θ N j) (vac θ N j - vac θ N k) := by
    intro i j k
    rw [← clockwise_neg]
    congr! 1 <;> ring
  induction t generalizing i with
  | nil => exact iff_of_true (isFan_nil _ _) (mono_nil _ _ _)
  | cons j t ih =>
    rcases t with _ | ⟨k, t⟩
    · rw [isFan_single, mono_single, hre, neg_lt_neg_iff, Nat.cast_lt]
    · have ih' : IsFan (fun k => -vac θ N k) j (k :: t) ↔ _ := ih (i := j)
      rw [isFan_cons_cons, mono_cons_cons, hre, hc, neg_lt_neg_iff, Nat.cast_lt]
      refine Iff.trans (and_congr_right fun _ => and_congr_right fun _ => ih') ?_
      constructor
      · rintro ⟨h1, h2, h3⟩
        have h4 : pos k < pos j := by
          have := (List.pairwise_cons.mp h3.1).1 k (by simp)
          simp only at this; omega
        exact ⟨h1, (clockwise_upper h1 h4).mp h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        have h4 : pos k < pos j := by
          have := (List.pairwise_cons.mp h3.1).1 k (by simp)
          simp only at this; omega
        exact ⟨h1, (clockwise_upper h1 h4).mpr h2, h3⟩

end Thimbles.Rot
