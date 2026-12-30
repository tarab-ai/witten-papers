/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Sl2
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Representations of `sl₂` with bounded weights

Let `V` be a vector space of any dimension over a field of characteristic zero, and let `h`, `e`,
`f` be endomorphisms of `V` with `[e, f] = h`, `[h, e] = 2 e`, `[h, f] = -2 f`. For an integer `w`
let `V_w` be the eigenspace of `h` for the eigenvalue `w`. We assume that `V_w = 0` for all large
`|w|`. It is not assumed that `V` is the sum of the `V_w`: the theorems are about vectors in `V_w`.

## Main definitions

* `Sl2Relations h e f`: the relations in an associative ring. This is `IsSl2Triple` without the
  condition `h ≠ 0`, so the trivial representation is allowed.
* `Sl2Relations.weightSpace h w`: the eigenspace of `h` for the integer `w`.
* `Sl2Relations.BoundedWeights h d`: there are no weights `w` with `d < |w|`.

## Main results

* `Sl2Relations.mul_pow_succ_sub`: `e f ^ (n + 1) - f ^ (n + 1) e = (n + 1) f ^ n (h - n)`.
* `Sl2Relations.eq_zero_of_weight_neg`: if `w < 0`, `v ∈ V_w` and `f (e v) = 0`, then `v = 0`. In
  particular `e` is injective on `V_w`.
* `Sl2Relations.exists_eq_add`, `Sl2Relations.eq_zero_of_eq_apply`: `V_w` is the direct sum of
  `e V_{w-2}` and the kernel of `f` on `V_w`; see also
  `Sl2Relations.disjoint_and_sup_eq_weightSpace`.
* `Sl2Relations.bijOn_pow`: `e ^ k` is a bijection from `V_{-k}` to `V_k`.
* `Sl2Relations.apply_eq_zero_iff_pow`: for `w ≤ 1` and `v ∈ V_w`, `f v = 0` if and only if
  `e ^ (1 - w) v = 0`.
-/

open Module

/-- The relations of `sl₂` for three elements of an associative ring. -/
structure Sl2Relations {A : Type*} [Ring A] (h e f : A) : Prop where
  e_mul_f : e * f - f * e = h
  h_mul_e : h * e - e * h = 2 • e
  h_mul_f : h * f - f * h = -(2 • f)

namespace Sl2Relations

/-! ### Identities in a ring -/

section Ring

variable {A : Type*} [Ring A] {h e f : A}

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- An `sl₂`-triple of Mathlib, in an associative ring with the commutator as bracket, is the same
as three elements with the relations and `h ≠ 0`. -/
theorem isSl2Triple_iff : IsSl2Triple h e f ↔ h ≠ 0 ∧ Sl2Relations h e f :=
  ⟨fun H => ⟨H.h_ne_zero, H.lie_e_f, H.lie_h_e_nsmul, H.lie_h_f_nsmul⟩,
    fun H => ⟨H.1, H.2.e_mul_f, H.2.h_mul_e, H.2.h_mul_f⟩⟩

/-- The relations are preserved if `e` and `f` are exchanged and the sign of `h` is changed. -/
theorem symm (H : Sl2Relations h e f) : Sl2Relations (-h) f e where
  e_mul_f := by rw [← H.e_mul_f]; abel
  h_mul_e := by
    have := H.h_mul_f
    rw [neg_mul, mul_neg, ← neg_inj, ← this]; abel
  h_mul_f := by rw [neg_mul, mul_neg, ← H.h_mul_e]; abel

/-- A homomorphism of rings preserves the relations. -/
theorem map (H : Sl2Relations h e f) {B : Type*} [Ring B] (φ : A →+* B) :
    Sl2Relations (φ h) (φ e) (φ f) where
  e_mul_f := by rw [← map_mul, ← map_mul, ← map_sub, H.e_mul_f]
  h_mul_e := by rw [← map_mul, ← map_mul, ← map_sub, H.h_mul_e, map_nsmul]
  h_mul_f := by rw [← map_mul, ← map_mul, ← map_sub, H.h_mul_f, map_neg, map_nsmul]

/-- The commutator of `e` and a power of `f`. -/
theorem mul_pow_succ_sub (H : Sl2Relations h e f) (n : ℕ) :
    e * f ^ (n + 1) - f ^ (n + 1) * e = (n + 1) • (f ^ n * (h - (n : ℤ) • 1)) := by
  have hfh : h * f = f * h - 2 • f := by rw [sub_eq_iff_eq_add'.1 H.h_mul_f]; abel
  have hef : e * f = f * e + h := by rw [← H.e_mul_f]; abel
  induction n with
  | zero => simp [H.e_mul_f]
  | succ n ih =>
    have key : e * f ^ (n + 1) = f ^ (n + 1) * e + (n + 1) • (f ^ n * (h - (n : ℤ) • 1)) := by
      rw [← ih]; abel
    rw [pow_succ f (n + 1), ← mul_assoc, key, add_mul, mul_assoc, hef, mul_add]
    rw [smul_mul_assoc, mul_assoc (f ^ n), sub_mul, hfh]
    have e1 : f ^ n * (f * h) = f ^ (n + 1) * h := by rw [pow_succ, mul_assoc]
    have e2 : f ^ (n + 1) * (f * e) = f ^ (n + 1 + 1) * e := by rw [pow_succ f (n + 1), mul_assoc]
    simp only [mul_sub, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, e1, e2, ← pow_succ]
    simp only [← natCast_zsmul]
    push_cast
    module

end Ring

/-! ### Weight spaces -/

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {h e f : End k V} {d : ℕ}

/-- The space of the vectors of weight `w`. -/
def weightSpace (h : End k V) (w : ℤ) : Submodule k V := h.eigenspace (w : k)

theorem mem_weightSpace {w : ℤ} {v : V} : v ∈ weightSpace h w ↔ h v = (w : k) • v :=
  End.mem_eigenspace_iff

theorem weightSpace_neg (w : ℤ) : weightSpace (-h) (-w) = weightSpace h w := by
  ext v
  rw [mem_weightSpace, mem_weightSpace, LinearMap.neg_apply, Int.cast_neg, neg_smul, neg_inj]

/-- There are no vectors `≠ 0` of a weight `w` with `d < |w|`. -/
def BoundedWeights (h : End k V) (d : ℕ) : Prop :=
  ∀ w : ℤ, (d : ℤ) < |w| → weightSpace h w = ⊥

theorem BoundedWeights.neg (hd : BoundedWeights h d) : BoundedWeights (-h) d := fun w hw => by
  rw [← neg_neg w, weightSpace_neg]
  exact hd _ (by rwa [abs_neg])

/-- If `V` is the sum of the weight spaces with `|w| ≤ d`, the weights are bounded by `d`. -/
theorem BoundedWeights.of_iSup_eq_top [CharZero k]
    (hV : ⨆ w ∈ Set.Icc (-d : ℤ) d, weightSpace h w = ⊤) : BoundedWeights h d := by
  intro w hw
  have hw0 := h.eigenspaces_iSupIndep.comp (Int.cast_injective (α := k)) w
  rw [disjoint_iff] at hw0
  rw [eq_bot_iff, ← hw0]
  refine le_inf le_rfl (le_top.trans (hV.ge.trans (iSup₂_le fun i hi => ?_)))
  refine le_iSup₂_of_le i ?_ le_rfl
  rintro rfl
  exact absurd (abs_le.2 hi) (not_le.2 hw)

theorem apply_mem_add_two (H : Sl2Relations h e f) {w : ℤ} {v : V} (hv : v ∈ weightSpace h w) :
    e v ∈ weightSpace h (w + 2) := by
  rw [mem_weightSpace] at hv ⊢
  have := LinearMap.congr_fun H.h_mul_e v
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, hv, map_smul, LinearMap.smul_apply] at this
  rw [sub_eq_iff_eq_add.1 this]
  push_cast
  module

theorem apply_mem_sub_two (H : Sl2Relations h e f) {w : ℤ} {v : V} (hv : v ∈ weightSpace h w) :
    f v ∈ weightSpace h (w - 2) := by
  rw [← weightSpace_neg] at hv ⊢
  rw [neg_sub', sub_neg_eq_add]
  exact H.symm.apply_mem_add_two hv

theorem pow_apply_mem (H : Sl2Relations h e f) {w : ℤ} {v : V} (hv : v ∈ weightSpace h w) (n : ℕ) :
    (e ^ n) v ∈ weightSpace h (w + 2 * n) := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    convert H.apply_mem_add_two ih using 2
    push_cast; ring

theorem pow_apply_mem' (H : Sl2Relations h e f) {w : ℤ} {v : V} (hv : v ∈ weightSpace h w)
    (n : ℕ) : (f ^ n) v ∈ weightSpace h (w - 2 * n) := by
  rw [← weightSpace_neg] at hv ⊢
  convert H.symm.pow_apply_mem hv n using 2
  ring

/-- On a vector of bounded weight a large power of `f` is zero. -/
theorem exists_pow_apply_eq_zero (H : Sl2Relations h e f) (hd : BoundedWeights h d) {w : ℤ} {v : V}
    (hv : v ∈ weightSpace h w) : ∃ r : ℕ, (f ^ r) v = 0 := by
  refine ⟨d + w.natAbs + 1, ?_⟩
  have := H.pow_apply_mem' hv (d + w.natAbs + 1)
  rwa [hd _ (by rw [lt_abs]; right; omega), Submodule.mem_bot] at this

/-- The action of `e` on `f ^ (n + 1) v`. -/
theorem apply_pow_succ_apply (H : Sl2Relations h e f) {w : ℤ} {v : V} (hv : v ∈ weightSpace h w)
    (n : ℕ) :
    e ((f ^ (n + 1)) v) = (f ^ (n + 1)) (e v) + (((n + 1) * (w - n) : ℤ) : k) • (f ^ n) v := by
  have := LinearMap.congr_fun (H.mul_pow_succ_sub n) v
  rw [mem_weightSpace] at hv
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, hv, one_apply_eq_self,
    map_sub, map_smul, map_zsmul] at this
  rw [sub_eq_iff_eq_add'.1 this]
  push_cast
  module

/-! ### The kernels of `e` and `f` -/

variable [CharZero k]

/-- A vector of negative weight with `f (e v) = 0` is zero, if it is killed by a power of `f`. -/
theorem eq_zero_of_weight_neg_of_pow (H : Sl2Relations h e f) {w : ℤ} (hw : w < 0) {v : V}
    (hv : v ∈ weightSpace h w) (hev : f (e v) = 0) (r : ℕ) (hr : (f ^ r) v = 0) : v = 0 := by
  induction r with
  | zero => simpa using hr
  | succ r ih =>
    refine ih ?_
    have := H.apply_pow_succ_apply hv r
    rw [hr, map_zero, pow_succ, mul_apply_eq_comp, hev, map_zero, zero_add] at this
    refine (smul_eq_zero.1 this.symm).resolve_left (Int.cast_ne_zero.2 ?_)
    exact mul_ne_zero (by positivity) (by omega)

/-- If `w < 0`, `v ∈ V_w` and `f (e v) = 0`, then `v = 0`. -/
theorem eq_zero_of_weight_neg (H : Sl2Relations h e f) (hd : BoundedWeights h d) {w : ℤ}
    (hw : w < 0) {v : V} (hv : v ∈ weightSpace h w) (hev : f (e v) = 0) : v = 0 :=
  let ⟨r, hr⟩ := H.exists_pow_apply_eq_zero hd hv
  H.eq_zero_of_weight_neg_of_pow hw hv hev r hr

/-- `e` is injective on the vectors of a negative weight. -/
theorem injOn_of_weight_neg (H : Sl2Relations h e f) (hd : BoundedWeights h d) {w : ℤ}
    (hw : w < 0) : Set.InjOn e (weightSpace h w) := fun x hx y hy hxy =>
  sub_eq_zero.1 <| H.eq_zero_of_weight_neg hd hw (sub_mem hx hy) (by simp [hxy])

/-- A vector of positive weight with `e (f v) = 0` is zero. -/
theorem eq_zero_of_weight_pos (H : Sl2Relations h e f) (hd : BoundedWeights h d) {w : ℤ}
    (hw : 0 < w) {v : V} (hv : v ∈ weightSpace h w) (hfv : e (f v) = 0) : v = 0 := by
  rw [← weightSpace_neg] at hv
  exact H.symm.eq_zero_of_weight_neg hd.neg (neg_lt_zero.2 hw) hv hfv

/-! ### The decomposition of a weight space -/

/-- The sum of `e V_{w-2}` and the kernel of `f` on `V_w` is direct. -/
theorem eq_zero_of_eq_apply (H : Sl2Relations h e f) (hd : BoundedWeights h d) {w : ℤ} {u : V}
    (hu : u ∈ weightSpace h (w - 2)) (hf : f (e u) = 0) : e u = 0 := by
  rcases lt_or_ge 0 w with hw | hw
  · refine H.eq_zero_of_weight_pos hd hw ?_ (by rw [hf, map_zero])
    simpa using H.apply_mem_add_two hu
  · rw [H.eq_zero_of_weight_neg hd (by omega) hu hf, map_zero]

private theorem exists_eq_add_of_nonpos (H : Sl2Relations h e f) {w : ℤ} (hw : w ≤ 0) (r : ℕ) :
    ∀ v ∈ weightSpace h w, (f ^ (r + 1)) v = 0 →
      ∃ u ∈ weightSpace h (w - 2), ∃ p ∈ weightSpace h w, f p = 0 ∧ v = e u + p := by
  induction r with
  | zero => exact fun v hv hr => ⟨0, zero_mem _, v, hv, by simpa using hr, by simp⟩
  | succ r ih =>
    intro v hv hr
    set c : k := (((r + 1) * (r + 2 - w) : ℤ) : k) with hc
    have hc0 : c ≠ 0 := Int.cast_ne_zero.2 (mul_ne_zero (by positivity) (by omega))
    have hfv := H.apply_mem_sub_two hv
    have hefv : e (f v) ∈ weightSpace h w := by simpa using H.apply_mem_add_two hfv
    have key : (f ^ (r + 1)) (e (f v)) = c • (f ^ (r + 1)) v := by
      have h1 := H.apply_pow_succ_apply hfv r
      have h2 : (f ^ (r + 1)) (f v) = 0 := by rw [← mul_apply_eq_comp, ← pow_succ, hr]
      have h3 : (f ^ r) (f v) = (f ^ (r + 1)) v := by rw [← mul_apply_eq_comp, ← pow_succ]
      rw [h2, map_zero, h3] at h1
      rw [eq_neg_of_add_eq_zero_left h1.symm, hc, ← neg_smul]
      congr 1
      push_cast; ring
    obtain ⟨u, hu, p, hp, hfp, hup⟩ := ih (v - c⁻¹ • e (f v))
      (sub_mem hv (Submodule.smul_mem _ _ hefv))
      (by rw [map_sub, map_smul, key, inv_smul_smul₀ hc0, sub_self])
    refine ⟨u + c⁻¹ • f v, add_mem hu (Submodule.smul_mem _ _ hfv), p, hp, hfp, ?_⟩
    rw [map_add, map_smul, add_right_comm, ← hup, sub_add_cancel]

/-- For `w ≤ 0` a vector of weight `w` is the sum of an element of `e V_{w-2}` and an element of
the kernel of `f`. -/
private theorem exists_eq_add_nonpos (H : Sl2Relations h e f) (hd : BoundedWeights h d) {w : ℤ}
    (hw : w ≤ 0) {v : V} (hv : v ∈ weightSpace h w) :
    ∃ u ∈ weightSpace h (w - 2), ∃ p ∈ weightSpace h w, f p = 0 ∧ v = e u + p := by
  obtain ⟨r, hr⟩ := H.exists_pow_apply_eq_zero hd hv
  exact H.exists_eq_add_of_nonpos hw r v hv (by rw [pow_succ', mul_apply_eq_comp, hr, map_zero])

/-- Let `w ≥ 0`. A subspace that contains all vectors `f ^ j q`, `q` of weight `w + 2 j` in the
kernel of `e`, contains all vectors of weight `w`. -/
theorem weightSpace_le_of_forall (H : Sl2Relations h e f) (hd : BoundedWeights h d) {w : ℤ}
    (hw : 0 ≤ w) (N : Submodule k V)
    (hN : ∀ (j : ℕ), ∀ q ∈ weightSpace h (w + 2 * j), e q = 0 → (f ^ j) q ∈ N) :
    weightSpace h w ≤ N := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (d : ℤ) < w + 2 * n := ⟨d + 1, by push_cast; omega⟩
  induction n generalizing w N with
  | zero => rw [hd w (by rw [lt_abs]; left; simpa using hn)]; exact bot_le
  | succ n ih =>
    intro v hv
    have hv' : v ∈ weightSpace (-h) (-w) := by rwa [weightSpace_neg]
    obtain ⟨u, hu, q, hq, heq, rfl⟩ := H.symm.exists_eq_add_nonpos hd.neg (by omega) hv'
    rw [show -w - 2 = -(w + 2) by ring, weightSpace_neg] at hu
    rw [weightSpace_neg] at hq
    refine add_mem ?_ (by simpa using hN 0 q (by simpa using hq) heq)
    refine ih (w := w + 2) (by omega) (N.comap f) (fun j q hq heq => ?_) (by push_cast at hn; omega)
      hu
    rw [Submodule.mem_comap, ← mul_apply_eq_comp, ← pow_succ']
    refine hN (j + 1) q ?_ heq
    convert hq using 2
    push_cast; ring

/-- For `w > 0` every vector of weight `w` is in the image of `e`. -/
theorem exists_eq_apply_of_weight_pos (H : Sl2Relations h e f) (hd : BoundedWeights h d) {w : ℤ}
    (hw : 0 < w) {v : V} (hv : v ∈ weightSpace h w) : ∃ u ∈ weightSpace h (w - 2), e u = v := by
  refine H.weightSpace_le_of_forall hd hw.le ((weightSpace h (w - 2)).map e) (fun j q hq heq => ?_)
    hv
  have h1 := H.apply_pow_succ_apply hq j
  have hc : ((((j : ℤ) + 1) * (w + 2 * j - j) : ℤ) : k) ≠ 0 :=
    Int.cast_ne_zero.2 (mul_ne_zero (by positivity) (by omega))
  rw [heq, map_zero, zero_add] at h1
  refine ⟨(((((j : ℤ) + 1) * (w + 2 * j - j) : ℤ) : k))⁻¹ • (f ^ (j + 1)) q,
    Submodule.smul_mem _ _ ?_, by rw [map_smul, h1, inv_smul_smul₀ hc]⟩
  convert H.pow_apply_mem' hq (j + 1) using 2
  push_cast; ring

/-- Every vector of weight `w` is the sum of an element of `e V_{w-2}` and a vector of weight `w`
in the kernel of `f`. -/
theorem exists_eq_add (H : Sl2Relations h e f) (hd : BoundedWeights h d) {w : ℤ} {v : V}
    (hv : v ∈ weightSpace h w) :
    ∃ u ∈ weightSpace h (w - 2), ∃ p ∈ weightSpace h w, f p = 0 ∧ v = e u + p := by
  rcases lt_or_ge 0 w with hw | hw
  · obtain ⟨u, hu, rfl⟩ := H.exists_eq_apply_of_weight_pos hd hw hv
    exact ⟨u, hu, 0, zero_mem _, map_zero _, (add_zero _).symm⟩
  · exact H.exists_eq_add_nonpos hd hw hv

/-- `V_w` is the direct sum of `e V_{w-2}` and the kernel of `f` on `V_w`. -/
theorem disjoint_and_sup_eq_weightSpace (H : Sl2Relations h e f) (hd : BoundedWeights h d) (w : ℤ) :
    Disjoint ((weightSpace h (w - 2)).map e) (LinearMap.ker f ⊓ weightSpace h w) ∧
      (weightSpace h (w - 2)).map e ⊔ (LinearMap.ker f ⊓ weightSpace h w) = weightSpace h w := by
  refine ⟨Submodule.disjoint_def.2 ?_, le_antisymm (sup_le ?_ inf_le_right) fun v hv => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ ⟨hf, -⟩
    exact H.eq_zero_of_eq_apply hd hu hf
  · rintro _ ⟨u, hu, rfl⟩
    simpa using H.apply_mem_add_two hu
  · obtain ⟨u, hu, p, hp, hfp, rfl⟩ := H.exists_eq_add hd hv
    exact Submodule.add_mem_sup ⟨u, hu, rfl⟩ ⟨hfp, hp⟩

/-! ### The powers of `e` -/

omit [CharZero k] in
/-- If `e q = 0` and `q` has the weight `m`, then `e ^ i f ^ (i + j) q` is a multiple of `f ^ j q`,
and the factor is not zero in characteristic zero for `i + j ≤ m`. -/
theorem exists_pow_pow_apply (H : Sl2Relations h e f) {m : ℕ} {q : V} (hq : q ∈ weightSpace h m)
    (heq : e q = 0) (j i : ℕ) (hij : i + j ≤ m) :
    ∃ c : ℕ, 0 < c ∧ (e ^ i) ((f ^ (i + j)) q) = (c : k) • (f ^ j) q := by
  induction i with
  | zero => exact ⟨1, one_pos, by simp⟩
  | succ i ih =>
    obtain ⟨c, hc, hci⟩ := ih (by omega)
    refine ⟨(i + j + 1) * (m - (i + j)) * c, by positivity [show 0 < m - (i + j) by omega], ?_⟩
    have h1 := H.apply_pow_succ_apply hq (i + j)
    rw [heq, map_zero, zero_add] at h1
    rw [pow_succ, mul_apply_eq_comp, show i + 1 + j = i + j + 1 by ring, h1, map_smul, hci,
      smul_smul]
    congr 1
    push_cast [Nat.cast_sub (show i + j ≤ m by omega)]
    ring

/-- For a vector `p` of weight `-m` in the kernel of `f`, `e ^ (m + 1) p = 0`. -/
theorem pow_succ_apply_eq_zero (H : Sl2Relations h e f) (hd : BoundedWeights h d) {m : ℕ} {p : V}
    (hp : p ∈ weightSpace h (-m)) (hfp : f p = 0) : (e ^ (m + 1)) p = 0 := by
  have hp' : p ∈ weightSpace (-h) m := by rwa [← neg_neg (m : ℤ), weightSpace_neg]
  have h1 := H.symm.apply_pow_succ_apply hp' m
  rw [hfp, map_zero, sub_self, mul_zero, Int.cast_zero, zero_smul, zero_add] at h1
  refine H.eq_zero_of_weight_pos hd (w := -m + 2 * (m + 1 : ℕ)) (by push_cast; omega)
    (H.pow_apply_mem hp (m + 1)) (by rw [h1, map_zero])

/-- `e ^ n` is injective on the vectors of weight `-n`. -/
theorem eq_zero_of_pow_apply_eq_zero (H : Sl2Relations h e f) (hd : BoundedWeights h d) {n : ℕ}
    {v : V} (hv : v ∈ weightSpace h (-n)) (h0 : (e ^ n) v = 0) : v = 0 := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, d < n + 2 * r := ⟨d + 1, by omega⟩
  induction r generalizing n v with
  | zero =>
    rwa [hd _ (by rw [abs_neg, lt_abs]; left; push_cast at hr ⊢; omega), Submodule.mem_bot] at hv
  | succ r ih =>
    obtain ⟨u, hu, p, hp, hfp, rfl⟩ := H.exists_eq_add hd hv
    have hp0 := H.pow_succ_apply_eq_zero hd hp hfp
    have hu0 : u = 0 := by
      refine ih (n := n + 2) (by convert hu using 2; push_cast; ring) ?_ (by omega)
      have : (e ^ (n + 1)) (e u + p) = 0 := by rw [pow_succ', mul_apply_eq_comp, h0, map_zero]
      rwa [map_add, hp0, add_zero, ← mul_apply_eq_comp, ← pow_succ] at this
    subst hu0
    rw [map_zero, zero_add] at h0 ⊢
    have hp' : p ∈ weightSpace (-h) n := by rwa [← neg_neg (n : ℤ), weightSpace_neg]
    obtain ⟨c, hc, hcp⟩ := H.symm.exists_pow_pow_apply hp' hfp 0 n (by omega)
    rw [add_zero, h0, map_zero, pow_zero, one_apply_eq_self] at hcp
    exact (smul_eq_zero.1 hcp.symm).resolve_left (Nat.cast_ne_zero.2 hc.ne')

/-- `e ^ n` is a bijection from the vectors of weight `-n` to the vectors of weight `n`. -/
theorem bijOn_pow (H : Sl2Relations h e f) (hd : BoundedWeights h d) (n : ℕ) :
    Set.BijOn (e ^ n) (weightSpace h (-n)) (weightSpace h n) := by
  refine ⟨fun v hv => SetLike.mem_coe.2 ?_, fun x hx y hy hxy => ?_, ?_⟩
  · convert H.pow_apply_mem hv n using 2
    ring
  · exact sub_eq_zero.1 <| H.eq_zero_of_pow_apply_eq_zero hd (sub_mem hx hy)
      (by rw [map_sub, sub_eq_zero]; exact hxy)
  · refine H.weightSpace_le_of_forall hd (Int.natCast_nonneg n) ((weightSpace h (-n)).map (e ^ n))
      fun j q hq heq => ?_
    obtain ⟨c, hc, hcq⟩ := H.exists_pow_pow_apply (m := n + 2 * j) (by exact_mod_cast hq) heq j n
      (by omega)
    refine ⟨(c : k)⁻¹ • (f ^ (n + j)) q, Submodule.smul_mem _ _ ?_, ?_⟩
    · convert H.pow_apply_mem' hq (n + j) using 2
      push_cast; ring
    · rw [map_smul, hcq, inv_smul_smul₀ (Nat.cast_ne_zero.2 hc.ne')]

/-- For a vector `v` of weight `1 - n` the conditions `f v = 0` and `e ^ n v = 0` are
equivalent. -/
theorem apply_eq_zero_iff_pow (H : Sl2Relations h e f) (hd : BoundedWeights h d) {n : ℕ} {v : V}
    (hv : v ∈ weightSpace h (1 - n)) : f v = 0 ↔ (e ^ n) v = 0 := by
  cases n with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    refine ⟨fun hf => ?_, fun h0 => by rw [h0, map_zero]⟩
    exact H.eq_zero_of_weight_pos hd (by norm_num) hv (by rw [hf, map_zero])
  | succ m =>
    have hv' : v ∈ weightSpace h (-m) := by convert hv using 2; push_cast; ring
    refine ⟨fun hf => H.pow_succ_apply_eq_zero hd hv' hf, fun h0 => ?_⟩
    obtain ⟨u, hu, p, hp, hfp, rfl⟩ := H.exists_eq_add hd hv'
    rw [map_add, H.pow_succ_apply_eq_zero hd hp hfp, add_zero, ← mul_apply_eq_comp,
      ← pow_succ] at h0
    rw [H.eq_zero_of_pow_apply_eq_zero hd (n := m + 2) (by convert hu using 2; push_cast; ring) h0,
      map_zero, zero_add, hfp]

/-! ### Example: the representation of dimension three -/

section Example

/-- The endomorphism of `ℚ³` given by a matrix. -/
private abbrev ofMatrix : Matrix (Fin 3) (Fin 3) ℚ ≃ₐ[ℚ] End ℚ (Fin 3 → ℚ) := Matrix.toLinAlgEquiv'

private theorem relations_matrix : Sl2Relations (A := Matrix (Fin 3) (Fin 3) ℚ)
    !![-2, 0, 0; 0, 0, 0; 0, 0, 2] !![0, 0, 0; 2, 0, 0; 0, 1, 0] !![0, 1, 0; 0, 0, 2; 0, 0, 0] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three]

private theorem boundedWeights_matrix :
    BoundedWeights (ofMatrix !![-2, 0, 0; 0, 0, 0; 0, 0, 2]) 2 := by
  intro w hw
  rw [eq_bot_iff]
  intro v hv
  rw [mem_weightSpace] at hv
  have h2 : (2 : ℤ) < |w| := by exact_mod_cast hw
  have h0 : (w : ℚ) ≠ 0 := Int.cast_ne_zero.2 (by rintro rfl; simp at h2)
  have h1 : (w : ℚ) - 2 ≠ 0 := by exact_mod_cast (show w - 2 ≠ 0 by rintro h; grind)
  have h3 : (w : ℚ) + 2 ≠ 0 := by exact_mod_cast (show w + 2 ≠ 0 by rintro h; grind)
  have e0 := congrFun hv 0
  have e1 := congrFun hv 1
  have e2 := congrFun hv 2
  simp [Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e0 e1 e2
  rw [Submodule.mem_bot]
  ext i
  fin_cases i
  · exact (mul_eq_zero.1 (show ((w : ℚ) + 2) * v 0 = 0 by linear_combination -e0)).resolve_left h3
  · exact e1.resolve_left (by exact_mod_cast h0)
  · exact e2.resolve_left fun h => h1 (by rw [← h, sub_self])

/-- For the representation of dimension three with the weights `-2, 0, 2` the theorem says that
`e ^ 2` maps the vectors of weight `-2` bijectively to the vectors of weight `2`. -/
example : Set.BijOn ⇑(ofMatrix !![0, 0, 0; 2, 0, 0; 0, 1, 0] ^ 2)
    (weightSpace (ofMatrix !![-2, 0, 0; 0, 0, 0; 0, 0, 2]) (-(2 : ℕ)))
    (weightSpace (ofMatrix !![-2, 0, 0; 0, 0, 0; 0, 0, 2]) (2 : ℕ)) :=
  (relations_matrix.map (ofMatrix : Matrix (Fin 3) (Fin 3) ℚ →+* End ℚ (Fin 3 → ℚ))).bijOn_pow
    boundedWeights_matrix 2

/-- In this representation `e ^ 2` sends the first basis vector to twice the third. -/
example : ⇑(ofMatrix !![0, 0, 0; 2, 0, 0; 0, 1, 0] ^ 2) ![1, 0, 0] = ![0, 0, 2] := by
  ext i
  fin_cases i <;>
    simp [pow_two, mul_apply_eq_comp, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

end Example

end Sl2Relations
