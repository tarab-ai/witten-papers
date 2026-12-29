-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesRot.HalfPlanes

/-!
# Half-plane fans as sets of vacua, with signs

`LineData T`: the Theory `T` has `R_ij = R` in the sense that every `R_J` is identified with `R` so that all
contractions are signs, and its fans are the sequences that increase for a function `f` on the vacua, with
interior vacua of one kind.  This holds for `T^N` in both half-planes (`lineN`, `lineM`).
`LineData.hopCube`: then `Hop(i, j)` is a cube with signs.
-/

universe u

open scoped TensorProduct
open CategoryTheory Thimbles.Model

namespace Thimbles.Rot

variable {R : Type u} [CommRing R] {N : ℕ} {θ : ℝ}

/-- See the introduction of this file. -/
structure LineData (T : Theory R (Fin N)) where
  D : T.Detector
  f₀ : D.Φ
  bij : ∀ i t, Function.Bijective (D.χ f₀ i t)
  f : Fin N → ℤ
  f_inj : Function.Injective f
  vis : Fin N → Prop
  dec : DecidablePred vis
  fan_iff : ∀ i t, IsFan T.z i t ↔ Mono f vis i t

/-- `T^N` for the positive half-plane. -/
noncomputable def lineN (R : Type u) [CommRing R] (hθ : SmallAngle θ N) : LineData (tN R θ N) where
  D := detN hθ
  f₀ := PUnit.unit
  bij i t := by
    have h : ⇑((detN (R := R) hθ).χ PUnit.unit i t) = pathOne i t := funext (locN_χ hθ PUnit.unit i t)
    rw [h]; exact (pathOne i t).bijective
  f m := pos m
  f_inj _ _ h := pos_injective (Nat.cast_injective h)
  vis := Lower
  dec := inferInstance
  fan_iff _ _ := isFan_pos_iff hθ

/-- `T^N` for the negative half-plane. -/
noncomputable def lineM (R : Type u) [CommRing R] (hθ : SmallAngle θ N) : LineData (tN R θ N).neg where
  D := detM R hθ
  f₀ := PUnit.unit
  bij i t := by
    have h : ⇑((detM R hθ).χ PUnit.unit i t) = pathOneM R θ i t := funext (locM_χ hθ PUnit.unit i t)
    rw [h]; exact (pathOneM R θ i t).bijective
  f m := -(pos m : ℤ)
  f_inj _ _ h := pos_injective (Nat.cast_injective (neg_injective h))
  vis m := ¬ Lower m
  dec := inferInstance
  fan_iff _ _ := isFan_neg_iff hθ

namespace LineData

variable {T : Theory R (Fin N)} (L : LineData T) {i j : Fin N}

/-- `R_J ≅ R`. -/
noncomputable def P (i : Fin N) (t : List (Fin N)) : T.path i t ≃ₗ[R] R :=
  LinearEquiv.ofBijective (L.D.χ L.f₀ i t) (L.bij i t)

lemma P_split {t : List (Fin N)} (h : IsFan T.z i t) {n : ℕ} (hn : n + 1 < t.length)
    (y : T.path i (t.eraseIdx n)) :
    L.P i t (T.split i t n hn y) = sgn T.deg L.D.s i t n • L.P i (t.eraseIdx n) y :=
  L.D.χ_split L.f₀ i t n hn h y

/-- The vacua that can stand between `i` and `j`. -/
def between (i j : Fin N) : Finset (Fin N) := @room N L.f L.vis L.dec i j

/-- The fan with the interior vacua `S`. -/
noncomputable def fanList (j : Fin N) (S : Finset (Fin N)) : List (Fin N) := listOf L.f_inj S ++ [j]

/-- The sign of the insertion of `m`: the result is the fan from `i` to `j` with the interior `S`. -/
noncomputable def sign (i j : Fin N) (S : Finset (Fin N)) (m : Fin N) : ℤˣ :=
  sgn T.deg L.D.s i (L.fanList j S) ((listOf L.f_inj S).idxOf m)

lemma inner_fanList (S : Finset (Fin N)) : inner (L.fanList j S) = S := by
  rw [fanList, inner_append, listOf_toFinset]

lemma isFan_fanList (hij : L.f i < L.f j) {S : Finset (Fin N)} (hS : S ⊆ L.between i j) :
    IsFan T.z i (L.fanList j S) := by
  let _ := L.dec
  exact (L.fan_iff _ _).mpr (mono_listOf L.f_inj hij hS)

lemma last_fanList (S : Finset (Fin N)) : last i (L.fanList j S) = j := last_append i j _

lemma fanList_inner (hij : L.f i < L.f j) {t : List (Fin N)} (h : IsFan T.z i t) (hl : last i t = j) :
    L.fanList j (inner t) = t := Mono.eq_listOf L.f_inj hij ((L.fan_iff _ _).mp h) hl

lemma inner_sub {t : List (Fin N)} (h : IsFan T.z i t) (hl : last i t = j) : inner t ⊆ L.between i j := by
  let _ := L.dec
  exact Mono.inner_subset ((L.fan_iff _ _).mp h) hl

include L in
lemma dropLast_nodup {t : List (Fin N)} (h : IsFan T.z i t) : t.dropLast.Nodup := by
  have h1 := (List.pairwise_cons.mp ((L.fan_iff _ _).mp h).1).2
  exact (nodup_of_pairwise h1).sublist (List.dropLast_sublist t)

lemma ne_nil (hij : L.f i < L.f j) {t : List (Fin N)} (hl : last i t = j) : t ≠ [] := by
  rintro rfl; rw [last_nil] at hl; rw [hl] at hij; exact lt_irrefl _ hij

lemma pathDeg_eq (hij : L.f i < L.f j) {t : List (Fin N)} (h : IsFan T.z i t) (hl : last i t = j) :
    T.pathDeg i t = (inner t).card + T.deg i j := by
  rw [pathDeg_fan T h (L.ne_nil hij hl), hl, inner, List.toFinset_card_of_nodup (L.dropLast_nodup h)]
  ring

lemma sign_eq (hij : L.f i < L.f j) {t : List (Fin N)} (h : IsFan T.z i t) (hl : last i t = j) (m : Fin N) :
    L.sign i j (inner t) m = sgn T.deg L.D.s i t (t.dropLast.idxOf m) := by
  have h1 := L.fanList_inner hij h hl
  have h2 : listOf L.f_inj (inner t) = t.dropLast := by
    have := congrArg List.dropLast h1
    rwa [fanList, List.dropLast_concat] at this
  rw [sign, h1, h2]

/-- The signs of two insertions anticommute. -/
lemma sign_anti (hij : L.f i < L.f j) {S : Finset (Fin N)} (hS : S ⊆ L.between i j) {m l : Fin N}
    (hm : m ∈ S) (hl : l ∈ S) (hne : m ≠ l) :
    L.sign i j S m * L.sign i j (S.erase m) l = -(L.sign i j S l * L.sign i j (S.erase l) m) := by
  -- it is enough to treat one of the two orders
  suffices key : ∀ m l : Fin N, m ∈ S → l ∈ S → m ≠ l →
      (listOf L.f_inj S).idxOf m < (listOf L.f_inj S).idxOf l →
      L.sign i j S l * L.sign i j (S.erase l) m = -(L.sign i j S m * L.sign i j (S.erase m) l) by
    have hm' : m ∈ listOf L.f_inj S := List.mem_toFinset.mp (by rw [listOf_toFinset]; exact hm)
    rcases lt_trichotomy ((listOf L.f_inj S).idxOf m) ((listOf L.f_inj S).idxOf l) with h | h | h
    · rw [key m l hm hl hne h, neg_neg]
    · exact absurd ((List.idxOf_inj hm').mp h) hne
    · exact key l m hl hm hne.symm h
  clear hm hl hne m l
  intro m l hm hl hne hlt
  set u := listOf L.f_inj S with hu
  have hfan := L.isFan_fanList hij hS
  have hlast : last i (L.fanList j S) = j := L.last_fanList S
  have hnd : u.Nodup := nodup_of_pairwise (listOf_pairwise L.f_inj S)
  have hm' : m ∈ u := List.mem_toFinset.mp (by rw [hu, listOf_toFinset]; exact hm)
  have hl' : l ∈ u := List.mem_toFinset.mp (by rw [hu, listOf_toFinset]; exact hl)
  have ha := List.idxOf_lt_length_iff.mpr hm'
  have hb := List.idxOf_lt_length_iff.mpr hl'
  have htl : L.fanList j S = u ++ [j] := rfl
  have hlen : (L.fanList j S).length = u.length + 1 := by rw [htl]; simp
  -- the lists after one removal
  have herase : ∀ x ∈ u, (L.fanList j S).eraseIdx (u.idxOf x) = L.fanList j (S.erase x) := by
    intro x hx
    have hx' := List.idxOf_lt_length_iff.mpr hx
    have h1 : IsFan T.z i ((L.fanList j S).eraseIdx (u.idxOf x)) := hfan.eraseIdx (by omega)
    have h2 : last i ((L.fanList j S).eraseIdx (u.idxOf x)) = j := by
      rw [last_eraseIdx i _ (by omega)]; exact hlast
    rw [← L.fanList_inner hij h1 h2, inner_eraseIdx (L.dropLast_nodup hfan) (by omega), L.inner_fanList]
    congr 2
    simp only [htl]
    rw [List.getElem_append_left hx', List.getElem_idxOf]
  have hu' : ∀ x ∈ u, listOf L.f_inj (S.erase x) = u.eraseIdx (u.idxOf x) := by
    intro x hx
    have hx' := List.idxOf_lt_length_iff.mpr hx
    have h1 := congrArg List.dropLast (herase x hx)
    rw [htl, List.eraseIdx_append_of_lt_length hx', List.dropLast_concat, fanList, List.dropLast_concat] at h1
    exact h1.symm
  obtain ⟨c, hc⟩ : ∃ c, u.idxOf l = c + 1 := ⟨u.idxOf l - 1, by omega⟩
  have hac : u.idxOf m ≤ c := by omega
  have key := L.D.sgn_comm i (L.fanList j S) hfan (u.idxOf m) c hac (by omega)
  have e1 : (u.eraseIdx (u.idxOf l)).idxOf m = u.idxOf m := by
    rw [List.eraseIdx_eq_take_drop_succ]
    have h3 : m ∈ u.take (u.idxOf l) := by
      rw [List.mem_take_iff_getElem]
      exact ⟨u.idxOf m, by omega, List.getElem_idxOf ha⟩
    rw [List.idxOf_append_of_mem h3]
    have h4 : u.idxOf m = (u.take (u.idxOf l) ++ u.drop (u.idxOf l)).idxOf m := by rw [List.take_append_drop]
    rw [h4, List.idxOf_append_of_mem h3]
  have e2 : (u.eraseIdx (u.idxOf m)).idxOf l = c := by
    have hnd' : (u.eraseIdx (u.idxOf m)).Nodup := hnd.sublist (List.eraseIdx_sublist _ _)
    have h3 : c < (u.eraseIdx (u.idxOf m)).length := by
      rw [List.length_eraseIdx_of_lt ha]; omega
    have h4 : (u.eraseIdx (u.idxOf m))[c]'h3 = l := by
      rw [List.getElem_eraseIdx_of_ge _ (by omega)]
      have : u[c + 1]'(by omega) = u[u.idxOf l]'hb := by congr 1; exact hc.symm
      rw [this, List.getElem_idxOf]
    rw [← hnd'.idxOf_getElem c h3, h4]
  unfold sign
  rw [← herase l hl', ← herase m hm', hu' l hl', hu' m hm', ← hu, e1, e2, hc]
  exact key

end LineData

end Thimbles.Rot
