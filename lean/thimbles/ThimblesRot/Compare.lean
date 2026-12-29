-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesRot.Amplitude

/-!
# The two descriptions of the differential on `C¹` agree

`ifaceD` is the differential of the complex `C_ik`; `dPlus`, `dMinus` are the components that enter the Maurer-Cartan
equation.  In coordinates both insert one vacuum `m` with the same sign.
-/

universe u

open scoped TensorProduct
open Thimbles.Model

namespace Thimbles.Rot

variable {R : Type u} [CommRing R] {N : ℕ} {θ : ℝ} {i m k : Fin N}

/-- The sign with which `d` inserts `m` between `i` and `k`. -/
theorem ifaceSign_single (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (h1 : pos i < pos m) (h2 : pos m < pos k) :
    ifaceSign (lineN R hθ) (lineM R hθ) i k {m} m =
      if Lower m then (if Lower i then 1 else -1) else -(if Lower i then 1 else -1) := by
  classical
  have h3 := index_facts h1 h2
  have hl : ∀ (f : Fin N → ℤ) (hf : Function.Injective f), listOf hf {m} = [m] := fun f hf =>
    eq_of_toFinset (f := f) (listOf_pairwise hf _) (List.pairwise_singleton _ _) (by
      rw [listOf_toFinset]; simp)
  have hN : m ∈ (lineN R hθ).between i k ↔ Lower m := by
    rw [LineData.mem_between]
    exact ⟨fun h => h.2.2, fun h => ⟨Nat.cast_lt.mpr h1, Nat.cast_lt.mpr h2, h⟩⟩
  by_cases hm : Lower m
  · have e1 : ({m} : Finset (Fin N)) ∩ (lineN R hθ).between i k = {m} :=
      Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr (hN.mpr hm))
    rw [ifaceSign, ite_eq_left (hN.mpr hm), ite_eq_left hm, e1, LineData.sign, LineData.fanList, hl]
    have e2 : ([m] : List (Fin N)).idxOf m = 0 := by simp
    rw [e2]
    refine Eq.trans ?_ (h3.2.1 hm)
    have := i.2
    have := m.2
    have := k.2
    have hi := pos_cases i
    have hm' := pos_cases m
    have hk := pos_cases k
    change signN i m k = signC i m k
    unfold signN signC
    unfold Lower at hm
    split_ifs <;> first | rfl | (exfalso; omega)
  · have hM : m ∈ (lineM R hθ).between k i := by
      rw [LineData.mem_between]
      exact ⟨neg_lt_neg (Nat.cast_lt.mpr h2), neg_lt_neg (Nat.cast_lt.mpr h1), hm⟩
    have e1 : ({m} : Finset (Fin N)) ∩ (lineM R hθ).between k i = {m} :=
      Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hM)
    have e0 : ({m} : Finset (Fin N)) ∩ (lineN R hθ).between i k = ∅ :=
      Finset.singleton_inter_of_notMem fun h => hm (hN.mp h)
    rw [ifaceSign, ite_eq_right fun h => hm (hN.mp h), ite_eq_right hm, e1, e0, LineData.sign, LineData.fanList, hl]
    have e2 : ([m] : List (Fin N)).idxOf m = 0 := by simp
    rw [e2]
    have e3 : (tN R θ N).deg i k = if Lower i then 1 else 0 := h3.2.2.2.2 hm
    rw [e3]
    change _ * (1 : ℤˣ) = _
    split_ifs <;> simp

/-- **The differential `C¹ → C²` in coordinates.**  The coordinate of `d y` at the fans with the interior vacuum `m` is
`±` the coordinate of `y`, with the sign that appears in `dPlus_num`, `dMinus_num`. -/
theorem ifaceD_degree_one (hθ : SmallAngle θ N) (h1 : pos i < pos m) (h2 : pos m < pos k)
    (y : IfaceTerm (tN R θ N) i k 1) :
    ∃ (hij : pos i < pos k) (hS : ({m} : Finset (Fin N)) ⊆ middle (lineN R hθ) (lineM R hθ) i k ∧
        ((({m} : Finset (Fin N)).card : ℕ) : ℤ) = 0 + 1),
      ifaceCoord (lineN R hθ) (lineM R hθ) (iface_hyp hθ hij).1 (iface_hyp hθ hij).2.1 (iface_hyp hθ hij).2.2.1
        (iface_hyp hθ hij).2.2.2 (r := 0 + 1) rfl (ifaceD (tN R θ N) i k 1 (1 + 1) rfl y) ⟨{m}, hS⟩ =
      (if Lower m then (if Lower i then 1 else -1) else -(if Lower i then 1 else -1) : ℤˣ) •
        ext (ifaceCoord (lineN R hθ) (lineM R hθ) (iface_hyp hθ hij).1 (iface_hyp hθ hij).2.1 (iface_hyp hθ hij).2.2.1
          (iface_hyp hθ hij).2.2.2 (r := 0) rfl y) ∅ := by
  refine ⟨h1.trans h2, ⟨Finset.singleton_subset_iff.mpr ((mem_middle hθ).mpr ⟨h1, h2⟩), by simp⟩, ?_⟩
  refine (iface_coord (lineN R hθ) (lineM R hθ) _ _ _ _ (r := 0) rfl rfl y _).trans ?_
  rw [Finset.sum_singleton, ifaceSign_single R hθ h1 h2, Finset.erase_singleton]

end Thimbles.Rot
