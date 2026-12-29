-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import Thimbles

/-!
# Fans of vacua (Gaiotto-Moore-Witten, Sections 2.1 and 2.2)

`𝕍` is the set of vacua, `z : 𝕍 → ℂ` the vacuum weights, `z_ij = z_i - z_j`.
`H` is always the positive half-plane `x ≥ x₀`; so `z_ij ∈ H` means `0 < Re z_ij`
(GMW, footnote 5).

* `IsCyclicFan z i j k`: a cyclic fan of three vacua, GMW (2.1).
* `IsFan z i t`: the sequence `i :: t` is a half-plane fan, GMW Section 2.2, Definition b.):
  the rays through `z_(j_k, j_(k+1))` lie in `H` and are ordered clockwise.

General facts, for arbitrary weights: if an interior vacuum `m` is removed from a half-plane fan,
the rest is a half-plane fan (`IsFan.eraseIdx`), and `m` forms a cyclic fan with its two
neighbours (`IsFan.cyclic`).
-/

open scoped ComplexConjugate

namespace Thimbles.Model

variable {𝕍 : Type}

/-- The edges `z_(j₁j₂), z_(j₂j₃), …` of the sequence `J = i :: t` of vacua. -/
def edges (z : 𝕍 → ℂ) : 𝕍 → List 𝕍 → List ℂ
  | _, [] => []
  | i, j :: t => (z i - z j) :: edges z j t

/-- `J = i :: t` is a **half-plane fan** for the positive half-plane: all `z_(j_k, j_(k+1))` lie in
the half-plane, and the rays from the origin through them are ordered clockwise, that is, their
arguments decrease. -/
structure IsFan (z : 𝕍 → ℂ) (i : 𝕍) (t : List 𝕍) : Prop where
  pos : ∀ e ∈ edges z i t, 0 < e.re
  clockwise : (edges z i t).Pairwise fun e e' => e'.arg < e.arg

/-- `Im (u * conj v) > 0`: the ray through `v` is reached from the ray through `u` by a clockwise
rotation by an angle less than `π`. -/
def Clockwise (u v : ℂ) : Prop := 0 < (u * conj v).im

/-- `{i, j, k}` is a **cyclic fan of three vacua**, GMW (2.1): `Im (z_(k-1,k) conj z_(k,k+1)) > 0`
for all `k`, the indices being cyclic. -/
structure IsCyclicFan (z : 𝕍 → ℂ) (i j k : 𝕍) : Prop where
  h₁ : Clockwise (z i - z j) (z j - z k)
  h₂ : Clockwise (z j - z k) (z k - z i)
  h₃ : Clockwise (z k - z i) (z i - z j)

lemma IsCyclicFan.rotate {z : 𝕍 → ℂ} {i j k : 𝕍} (h : IsCyclicFan z i j k) : IsCyclicFan z j k i :=
  ⟨h.h₂, h.h₃, h.h₁⟩

lemma clockwise_iff {u v : ℂ} : Clockwise u v ↔ 0 < u.im * v.re - u.re * v.im := by
  rw [Clockwise, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  constructor <;> intro h <;> linarith

/-- In the right half-plane the arguments decrease exactly along clockwise rotations. -/
lemma arg_lt_arg_iff {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) : v.arg < u.arg ↔ Clockwise u v := by
  have h1 : ∀ {w : ℂ}, 0 < w.re → w.arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro w hw
    exact abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  rw [← Real.strictMonoOn_tan.lt_iff_lt (h1 hv) (h1 hu), Complex.tan_arg, Complex.tan_arg,
    div_lt_div_iff₀ hv hu, clockwise_iff, sub_pos]
  constructor <;> intro h <;> linarith

lemma isFan_nil (z : 𝕍 → ℂ) (i : 𝕍) : IsFan z i [] := ⟨by simp [edges], by simp [edges]⟩

lemma isFan_single {z : 𝕍 → ℂ} {i j : 𝕍} : IsFan z i [j] ↔ 0 < (z i - z j).re :=
  ⟨fun h => h.pos _ (by simp [edges]), fun h => ⟨by simpa [edges] using h, by simp [edges]⟩⟩

/-- For a half-plane fan it is enough to compare neighbouring edges. -/
lemma isFan_cons_cons {z : 𝕍 → ℂ} {i j k : 𝕍} {t : List 𝕍} : IsFan z i (j :: k :: t) ↔
    0 < (z i - z j).re ∧ Clockwise (z i - z j) (z j - z k) ∧ IsFan z j (k :: t) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := h1 (z i - z j) (by simp [edges])
    have h4 := h1 (z j - z k) (by simp [edges])
    refine ⟨h3, (arg_lt_arg_iff h3 h4).mp ?_, fun e he => h1 e ?_, ?_⟩
    · exact (List.pairwise_cons.mp h2).1 _ (by simp [edges])
    · exact List.mem_cons_of_mem _ he
    · exact (List.pairwise_cons.mp h2).2
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun e he => ?_, List.pairwise_cons.mpr ⟨fun e he => ?_, h4⟩⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact h1
      · exact h3 e he
    · have h5 := (arg_lt_arg_iff h1 (h3 (z j - z k) (by simp [edges]))).mpr h2
      rcases List.mem_cons.mp he with rfl | he
      · exact h5
      · exact ((List.pairwise_cons.mp h4).1 e he).trans h5

lemma IsFan.tail {z : 𝕍 → ℂ} {i j : 𝕍} {t : List 𝕍} (h : IsFan z i (j :: t)) : IsFan z j t :=
  ⟨fun e he => h.pos e (List.mem_cons_of_mem _ he), (List.pairwise_cons.mp h.clockwise).2⟩

lemma IsFan.ne {z : 𝕍 → ℂ} {i j : 𝕍} {t : List 𝕍} (h : IsFan z i (j :: t)) : i ≠ j := by
  rintro rfl
  have := h.pos (z i - z i) (by simp [edges])
  simp at this

/-- An interior vacuum `m` of a half-plane fan `{…, i, m, j, …}` forms a cyclic fan `{i, m, j}`
with its neighbours. -/
lemma IsFan.cyclic {z : 𝕍 → ℂ} {i m j : 𝕍} {t : List 𝕍} (h : IsFan z i (m :: j :: t)) :
    IsCyclicFan z i m j := by
  have h1 := (isFan_cons_cons.mp h).2.1
  refine ⟨h1, ?_, ?_⟩ <;>
  · rw [clockwise_iff] at h1 ⊢
    simp only [Complex.sub_re, Complex.sub_im] at h1 ⊢
    nlinarith [h1]

/-- Removing the first interior vacuum. -/
lemma IsFan.erase_first {z : 𝕍 → ℂ} {i m j : 𝕍} {t : List 𝕍} (h : IsFan z i (m :: j :: t)) :
    IsFan z i (j :: t) := by
  obtain ⟨h1, h2, h3⟩ := isFan_cons_cons.mp h
  have h4 := h3.pos (z m - z j) (by simp [edges])
  have h5 : 0 < (z i - z j).re := by
    simp only [Complex.sub_re] at *; linarith
  rcases t with _ | ⟨k, t⟩
  · exact isFan_single.mpr h5
  · obtain ⟨h6, h7, h8⟩ := isFan_cons_cons.mp h3
    have h9 := h8.pos (z j - z k) (by simp [edges])
    refine isFan_cons_cons.mpr ⟨h5, ?_, h8⟩
    rw [clockwise_iff] at *
    simp only [Complex.sub_re, Complex.sub_im] at *
    by_contra h
    have h10 : (z i).im - (z j).im = ((z i).im - (z m).im) + ((z m).im - (z j).im) := by ring
    have h11 : (z i).re - (z j).re = ((z i).re - (z m).re) + ((z m).re - (z j).re) := by ring
    generalize (z i).re - (z m).re = a at *
    generalize (z i).im - (z m).im = a' at *
    generalize (z m).re - (z j).re = b at *
    generalize (z m).im - (z j).im = b' at *
    generalize (z j).re - (z k).re = c at *
    generalize (z j).im - (z k).im = c' at *
    rw [h10, h11] at h
    -- slopes: a'/a > b'/b > c'/c
    have h12 : c' * b < b' * c := by linarith
    have h13 : b' * a < a' * b := by linarith
    have h14 : 0 < b * (a' * c - a * c') := by nlinarith [mul_pos h1 h9]
    have h15 : 0 < a' * c - a * c' := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos h14 with h | h
      · exact h.2
      · linarith [h.1]
    nlinarith

/-- Replacing the second vacuum of a fan by a later start: if `{j} ∪ t` is replaced by a fan
`{j} ∪ t'` whose first edge is not more to the left, the whole sequence stays a fan. -/
lemma IsFan.cons_of_tail {z : 𝕍 → ℂ} {i j : 𝕍} {t : List 𝕍} (h : 0 < (z i - z j).re)
    (h' : ∀ e ∈ (edges z j t).head?, Clockwise (z i - z j) e) (ht : IsFan z j t) :
    IsFan z i (j :: t) := by
  rcases t with _ | ⟨k, t⟩
  · exact isFan_single.mpr h
  · exact isFan_cons_cons.mpr ⟨h, h' _ (by simp [edges]), ht⟩

/-- Removing an interior vacuum from a half-plane fan leaves a half-plane fan. -/
theorem IsFan.eraseIdx {z : 𝕍 → ℂ} {i : 𝕍} {t : List 𝕍} (h : IsFan z i t) {n : ℕ}
    (hn : n + 1 < t.length) : IsFan z i (t.eraseIdx n) := by
  induction n generalizing i t with
  | zero =>
    obtain ⟨m, j, t, rfl⟩ : ∃ m j t', t = m :: j :: t' := by
      match t, hn with
      | m :: j :: t', _ => exact ⟨m, j, t', rfl⟩
    exact h.erase_first
  | succ n ih =>
    obtain ⟨j, k, l, t, rfl⟩ : ∃ j k l t', t = j :: k :: l :: t' := by
      match t, hn with
      | j :: k :: l :: t', _ => exact ⟨j, k, l, t', rfl⟩
    have h2 := ih h.tail (by simpa using hn)
    obtain ⟨h3, h4, h5⟩ := isFan_cons_cons.mp h
    refine IsFan.cons_of_tail h3 ?_ h2
    rcases n with _ | n
    · -- the vacuum `k` is removed
      intro e he
      simp only [List.eraseIdx_cons_zero, edges, List.head?_cons, Option.mem_def,
        Option.some.injEq] at he
      subst he
      obtain ⟨h6, h7, h8⟩ := isFan_cons_cons.mp h5
      have h9 := h8.pos
      have h10 : IsFan z i (j :: l :: t) := by
        have := h5.erase_first
        refine isFan_cons_cons.mpr ⟨h3, ?_, this⟩
        have hl := this.pos (z j - z l) (by simp [edges])
        rw [clockwise_iff] at *
        have h11 : (z j - z l) = (z j - z k) + (z k - z l) := by ring
        have h12 : 0 < (z k - z l).re := h5.tail.pos _ (by simp [edges])
        have e1 : (z j - z l).re = (z j - z k).re + (z k - z l).re := by rw [h11, Complex.add_re]
        have e2 : (z j - z l).im = (z j - z k).im + (z k - z l).im := by rw [h11, Complex.add_im]
        rw [e1, e2]
        generalize (z i - z j).re = a at *
        generalize (z i - z j).im = a' at *
        generalize (z j - z k).re = b at *
        generalize (z j - z k).im = b' at *
        generalize (z k - z l).re = c at *
        generalize (z k - z l).im = c' at *
        have h14 : 0 < b * (a' * c - a * c') := by nlinarith [mul_pos h3 h12]
        have h15 : 0 < a' * c - a * c' := by
          rcases pos_and_pos_or_neg_and_neg_of_mul_pos h14 with h | h
          · exact h.2
          · linarith [h.1]
        nlinarith
      exact (isFan_cons_cons.mp h10).2.1
    · intro e he
      simp only [List.eraseIdx_cons_succ, edges, List.head?_cons, Option.mem_def,
        Option.some.injEq] at he
      subst he
      exact h4

/-- The last vacuum of the sequence `i :: t`. -/
def last (i : 𝕍) (t : List 𝕍) : 𝕍 := (i :: t).getLast (by simp)

@[simp] lemma last_nil (i : 𝕍) : last i [] = i := rfl
@[simp] lemma last_cons (i j : 𝕍) (t : List 𝕍) : last i (j :: t) = last j t := by
  simp [last]

lemma last_append (i j : 𝕍) (t : List 𝕍) : last i (t ++ [j]) = j := by
  induction t generalizing i with
  | nil => rfl
  | cons k t ih => rw [List.cons_append, last_cons, ih]

lemma last_eraseIdx (i : 𝕍) (t : List 𝕍) {n : ℕ} (hn : n + 1 < t.length) :
    last i (t.eraseIdx n) = last i t := by
  induction n generalizing i t with
  | zero =>
    match t, hn with
    | m :: j :: t', _ => simp
  | succ n ih =>
    match t, hn with
    | m :: t', hn => simpa using ih m t' (by simpa using hn)

end Thimbles.Model
