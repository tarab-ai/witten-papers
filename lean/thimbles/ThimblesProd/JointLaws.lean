-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProd.Joint

/-!
# The rules for the factors that meet

`Joint.Laws` and `Joint.AssocLaw` for the two kinds of joints, from three identities for `cup` and `con`
(`CupLaws`), each of which concerns four vacua:

* `con_cup_left`, `con_cup_right`: the two halves of the Leibniz rule for `i → j → d` and a vacuum `m` between `i`
  and `d`;
* `cup_cup`: the associativity for `i → j → k → d`, `j` and `k` upper vacua.
-/

universe u

open scoped TensorProduct

namespace Thimbles.Model.Theory

variable {R : Type u} [CommRing R] {𝕍 : Type} (T : Theory R 𝕍)

/-- `j` is an upper vacuum: at `j` two consecutive edges turn counterclockwise. -/
def Upper (j : 𝕍) : Prop :=
  ∀ i d, IsFan T.z i [j] → IsFan T.z j [d] → IsCyclicFan T.z i d j

/-- **The three identities for four vacua.** -/
structure CupLaws : Prop where
  /-- The edge `(i, j)` splits at `m`, before or after it meets the edge `(j, d)`. -/
  con_cup_left : ∀ i m j d, T.Upper j → IsFan T.z i [m, d] → IsFan T.z i [m, j] → IsFan T.z j [d] →
    ∀ x y, T.con i m d (T.cup i j d x y) = ((T.cup m j d).flip y).lTensor (T.space i m) (T.con i m j x)
  /-- The edge `(j, d)` splits at `m`, before or after it meets the edge `(i, j)`. -/
  con_cup_right : ∀ i m j d, T.Upper j → IsFan T.z i [m, d] → IsFan T.z i [j] → IsFan T.z j [m, d] →
    ∀ x y, T.con i m d (T.cup i j d x y) =
      (T.deg i j).negOnePow • (T.cup i j m x).rTensor (T.space m d) (T.con j m d y)
  /-- Three edges `(i, j)`, `(j, k)`, `(k, d)` meet, in the two possible orders. -/
  cup_cup : ∀ i j k d, T.Upper j → T.Upper k → IsFan T.z i [j] → IsFan T.z j [k] → IsFan T.z k [d] →
    ∀ x y w, T.cup i k d (T.cup i j k x y) w = T.cup i j d x (T.cup j k d y w)

variable {T}

/-- The degree of `cup` is `0`. -/
lemma Upper.deg_eq {j : 𝕍} (hj : T.Upper j) {i d : 𝕍} (h : IsFan T.z i [j]) (h' : IsFan T.z j [d]) :
    T.deg i d = T.deg i j + T.deg j d := by
  have h1 := T.deg_β i d j (hj i d h h')
  have h2 := T.deg_add i j h.ne
  have h3 := T.deg_add j d h'.ne
  omega

lemma isFan_head {z : 𝕍 → ℂ} {i j : 𝕍} {t : List 𝕍} (h : IsFan z i (j :: t)) : IsFan z i [j] :=
  isFan_single.mpr (h.pos _ (by simp [edges]))

lemma isFan_head₂ {z : 𝕍 → ℂ} {i j k : 𝕍} {t : List 𝕍} (h : IsFan z i (j :: k :: t)) :
    IsFan z i [j, k] := by
  obtain ⟨h1, h2, h3⟩ := isFan_cons_cons.mp h
  exact isFan_cons_cons.mpr ⟨h1, h2, isFan_head h3⟩

lemma Joint.cat_single {j : 𝕍} (J : T.Joint j) (i a : 𝕍) (B : List 𝕍) (p : T.space i a) (q : T.space a j)
    (v : T.path j B) : J.cat i [a] B (T.pcons₂ i a j [] (p ⊗ₜ q) (T.pone j)) v =
      T.pcons i a (J.g B) p (J.c a B q v) :=
  congrArg (T.pcons i a (J.g B) p) (J.cat_nil a B q v)

/-- **The rules for the webs without interior vertex.** -/
theorem lowerJoint_laws (j : 𝕍) : (T.lowerJoint j).Laws where
  ne_nil B _ := by simp [lowerJoint]
  length_g B := by simp [lowerJoint, add_comm]
  left i a B hn _ _ _ _ x v := by
    refine (T.split_head i a j B hn x v).trans ?_
    generalize T.con i a j x = y
    induction y using TensorProduct.inductionOn with
    | add y y' h h' =>
      simp only [map_add, LinearMap.add_apply]
      rw [h, h']
      rfl
    | tmul p q => exact ((T.lowerJoint j).cat_single i a B p q v).symm
  right i B n m hm hn h₁ e _ _ _ x v := by
    obtain rfl : m = n + 1 := by rw [hm]; exact add_comm 1 n
    have e' : B.eraseIdx n = B.eraseIdx n := rfl
    exact (congrArg _ (T.pathCast_pcons i j e' e x v)).trans (T.split_tail i j B n h₁ hn x v)

/-- **The rules for the webs with one interior vertex.** -/
theorem upperJoint_laws (hT : T.CupLaws) {j : 𝕍} (hj : T.Upper j) : (T.upperJoint j).Laws where
  ne_nil B hB := hB
  length_g B := (zero_add _).symm
  left i a B hn hB hf₁ hf₂ hf₃ x v := by
    rcases B with _ | ⟨d, B⟩
    · exact absurd rfl hB
    · refine T.pcons_ext (T.split i (a :: d :: B) 0 hn ∘ₗ (T.upperJoint j).c i (d :: B) x)
        ((T.upperJoint j).cat i [a] (d :: B) (T.pcons₂ i a j [] (T.con i a j x) (T.pone j))) (fun y w => ?_) v
      refine (T.split_head i a d B hn (T.cup i j d x y) w).trans ?_
      rw [hT.con_cup_left i a j d hj (isFan_head₂ hf₁) hf₂ (isFan_head hf₃) x y]
      generalize T.con i a j x = z
      induction z using TensorProduct.inductionOn with
      | add y y' h h' =>
        simp only [map_add, LinearMap.add_apply]
        rw [h, h']
        rfl
      | tmul p q => exact ((T.upperJoint j).cat_single i a (d :: B) p q (T.pcons j d B y w)).symm
  right i B n m hm hn h₁ e hf₁ hf₂ hf₃ x v := by
    obtain rfl : m = n := by rw [hm]; exact zero_add n
    rcases B with _ | ⟨d, B⟩
    · simp at hn
    rcases m with _ | n
    · rcases B with _ | ⟨d', B⟩
      · simp at hn
      · refine T.pcons_ext (T.split i (d :: d' :: B) 0 h₁ ∘ₗ (T.upperJoint j).c i (d' :: B) x)
          ((T.deg i j).negOnePow • (T.upperJoint j).c i (d :: d' :: B) x ∘ₗ T.split j (d :: d' :: B) 0 hn)
          (fun y w => ?_) v
        refine (T.split_head i d d' B h₁ (T.cup i j d' x y) w).trans ?_
        rw [hT.con_cup_right i d j d' hj (isFan_head₂ hf₁) hf₂ (isFan_head₂ hf₃) x y, map_zsmul_unit]
        change (T.deg i j).negOnePow • _ = (T.deg i j).negOnePow •
          (T.upperJoint j).c i (d :: d' :: B) x (T.split j (d :: d' :: B) 0 hn (T.pcons j d' B y w))
        refine congrArg (fun z => (T.deg i j).negOnePow • z) ?_
        refine Eq.trans ?_ (congrArg ((T.upperJoint j).c i (d :: d' :: B) x)
          (T.split_head j d d' B hn y w)).symm
        generalize T.con j d d' y = z
        induction z using TensorProduct.inductionOn with
        | add y y' h h' =>
          simp only [map_add, LinearMap.add_apply]
          rw [h, h']
          rfl
        | tmul p q => rfl
    · have hn' : n + 1 < B.length := by simpa using hn
      refine T.pcons_ext (T.split i (d :: B) (n + 1) h₁ ∘ₗ (T.upperJoint j).c i (d :: B.eraseIdx n) x)
          ((T.deg i j).negOnePow • (T.upperJoint j).c i (d :: B) x ∘ₗ T.split j (d :: B) (n + 1) hn)
          (fun y w => ?_) v
      refine (T.split_tail i d B n h₁ hn' (T.cup i j d x y) w).trans ?_
      rw [hj.deg_eq hf₂ (isFan_head hf₃), Int.negOnePow_add, mul_smul]
      refine congrArg (fun z => (T.deg i j).negOnePow • z) ?_
      refine Eq.trans ?_ (congrArg ((T.upperJoint j).c i (d :: B) x) (T.split_tail j d B n hn hn' y w)).symm
      exact (map_zsmul_unit ((T.upperJoint j).c i (d :: B) x) (T.deg j d).negOnePow
        (T.pcons j d B y (T.split d B n hn' w))).symm

lemma lowerJoint_assoc (j k : 𝕍) (K : T.Joint k) : (T.lowerJoint j).AssocLaw K := by
  intro i A' B C e e' _ _ _ _ _ x v w
  rcases A' with _ | ⟨a, A'⟩
  · have h1 := (List.cons.inj e).2
    simp at h1
  · obtain rfl : j = a := (List.cons.inj e).1
    obtain rfl : B = A' := List.append_cancel_right (List.cons.inj e).2
    rfl

lemma upperJoint_assoc {j k : 𝕍} (K : T.Joint k)
    (h : ∀ i C, C ≠ [] → IsFan T.z i [j] → IsFan T.z j [k] → IsFan T.z k C →
      ∀ (x : T.space i j) (y : T.space j k) (w : T.path k C),
      K.c i C (T.cup i j k x y) w = (T.upperJoint j).c i (K.g C) x (K.c j C y w)) :
    (T.upperJoint j).AssocLaw K := by
  intro i A' B C e e' hC _ hf₂ hf₃ hf₄ x v w
  obtain rfl : B = A' := List.append_cancel_right e
  rcases B with _ | ⟨b, B⟩
  · obtain ⟨y, rfl⟩ := T.exists_pone j k v
    refine (K.cat_nil i C (T.cup i j k x y) w).trans ((h i C hC hf₂ hf₃ hf₄ x y w).trans ?_)
    exact congrArg ((T.upperJoint j).c i (K.g C) x) (K.cat_nil j C y w).symm
  · refine T.pcons_ext ((K.cat i (b :: B) C).flip w ∘ₗ (T.upperJoint j).c i (b :: (B ++ [k])) x)
      ((T.upperJoint j).c i (b :: (B ++ K.g C)) x ∘ₗ (K.cat j (b :: B) C).flip w) (fun y w => ?_) v
    rfl

lemma upperJoint_lowerJoint_assoc (j k : 𝕍) : (T.upperJoint j).AssocLaw (T.lowerJoint k) :=
  upperJoint_assoc _ fun _ _ _ _ _ _ _ _ _ => rfl

lemma upperJoint_upperJoint_assoc (hT : T.CupLaws) {j k : 𝕍} (hj : T.Upper j) (hk : T.Upper k) :
    (T.upperJoint j).AssocLaw (T.upperJoint k) := by
  refine upperJoint_assoc _ fun i C hC h₁ h₂ h₃ x y w => ?_
  rcases C with _ | ⟨d, C⟩
  · exact absurd rfl hC
  · refine T.pcons_ext ((T.upperJoint k).c i (d :: C) (T.cup i j k x y))
      ((T.upperJoint j).c i (d :: C) x ∘ₗ (T.upperJoint k).c j (d :: C) y) (fun z w => ?_) w
    exact congrArg (fun q => T.pcons i d C q w) (hT.cup_cup i j k d hj hk h₁ h₂ (isFan_head h₃) x y z)

end Thimbles.Model.Theory
