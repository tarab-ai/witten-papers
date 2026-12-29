-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesRot.Tables
import ThimblesRot.ChainDG

/-!
# Interface amplitudes with the Chan-Paton spaces of the identity
(Gaiotto-Moore-Witten, Sections 5.1 and 6.1)

* `Theory.fuse a m c : R_am ⊗ R_mc → R_ac`: the contraction with the interior amplitude, GMW (5.9)-(5.12): the
  product of the vacuum category when the intermediate vacuum `m` disappears.
* `Amp T`: the elements `B = (B_ij)`, `B_ij ∈ R_ij ⊗ R_ji`, for `Re z_ij > 0`.
* `IsMC T η B`: the Maurer-Cartan equation `η d B + B · B = 0`, GMW (6.7), in all its components.

For `T^N` these are all elements of degree `1` and all components of degree `2`: `iface_degree_one`,
`iface_degree_two`.

* `isMC_iff`: in `T^N` the equation says `η n_ik = - n_im n_mk` for `m` lower, `η n_ik = n_im n_mk` for `m` upper.

Steps 3 and 5 of the paper are in `ThimblesRot.Edges`.
-/

universe u

open scoped TensorProduct
open Thimbles.Model

namespace Thimbles.Model

variable {R : Type u} [CommRing R] {𝕍 : Type}

/-- `φ ⊗ ψ ⊗ 1 : A ⊗ (B ⊗ C) → C`. -/
noncomputable def contract₂ {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (φ : A →ₗ[R] R) (ψ : B →ₗ[R] R) : A ⊗[R] (B ⊗[R] C) →ₗ[R] C :=
  (TensorProduct.lid R C).toLinearMap ∘ₗ
    TensorProduct.map φ ((TensorProduct.lid R C).toLinearMap ∘ₗ TensorProduct.map ψ LinearMap.id)

lemma contract₂_tmul {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (φ : A →ₗ[R] R) (ψ : B →ₗ[R] R) (a : A) (b : B) (c : C) :
    contract₂ φ ψ (a ⊗ₜ[R] (b ⊗ₜ[R] c)) = φ a • ψ b • c := by
  simp [contract₂, smul_comm (φ a)]

lemma contract₂_left {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (φ φ' : A →ₗ[R] R) (ψ : B →ₗ[R] R) (r : R) (t : A ⊗[R] (B ⊗[R] C)) :
    contract₂ (φ + φ') ψ t = contract₂ φ ψ t + contract₂ φ' ψ t ∧
    contract₂ (r • φ) ψ t = r • contract₂ φ ψ t := by
  constructor
  · unfold contract₂; rw [TensorProduct.map_add_left, LinearMap.comp_add, LinearMap.add_apply]
  · unfold contract₂; rw [TensorProduct.map_smul_left, LinearMap.comp_smul, LinearMap.smul_apply]

lemma contract₂_right {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (φ : A →ₗ[R] R) (ψ ψ' : B →ₗ[R] R) (r : R) (t : A ⊗[R] (B ⊗[R] C)) :
    contract₂ φ (ψ + ψ') t = contract₂ φ ψ t + contract₂ φ ψ' t ∧
    contract₂ φ (r • ψ) t = r • contract₂ φ ψ t := by
  constructor
  · unfold contract₂
    rw [TensorProduct.map_add_left, LinearMap.comp_add, TensorProduct.map_add_right, LinearMap.comp_add,
      LinearMap.add_apply]
  · unfold contract₂
    rw [TensorProduct.map_smul_left, LinearMap.comp_smul, TensorProduct.map_smul_right, LinearMap.comp_smul,
      LinearMap.smul_apply]

/-- **The product `R_am ⊗ R_mc → R_ac`**, GMW (5.9)-(5.12): `x ⊗ y ↦ K(x, ·) K(y, ·) β_(c,m,a)`, where
`β_(c,m,a) ∈ R_cm ⊗ R_ma ⊗ R_ac`.  The operator that pairs `y` with `R_cm` has degree `-1` and passes `x`; this
gives the Koszul sign. -/
noncomputable def Theory.fuse (T : Theory R 𝕍) (a m c : 𝕍) : T.space a m ⊗[R] T.space m c →ₗ[R] T.space a c :=
  (T.deg a m).negOnePow • TensorProduct.lift (LinearMap.mk₂ R
    (fun x y => contract₂ (T.K m c y) (T.K a m x) (T.β c m a))
    (fun x x' y => by rw [map_add]; exact (contract₂_right _ _ _ 0 _).1)
    (fun r x y => by rw [map_smul]; exact (contract₂_right _ _ 0 r _).2)
    (fun x y y' => by rw [map_add]; exact (contract₂_left _ _ _ 0 _).1)
    (fun r x y => by rw [map_smul]; exact (contract₂_left _ 0 _ r _).2))

lemma Theory.fuse_tmul (T : Theory R 𝕍) (a m c : 𝕍) (x : T.space a m) (y : T.space m c) :
    T.fuse a m c (x ⊗ₜ y) = (T.deg a m).negOnePow • contract₂ (T.K m c y) (T.K a m x) (T.β c m a) := rfl

/-- A sign as an element of `R`. -/
def sg (R : Type u) [CommRing R] (s : ℤˣ) : R := ((s : ℤ) : R)

section
variable (T : Theory R 𝕍)

/-- An element of degree `1` of `⊕ C_ij`, with components `B_ij ∈ R_ij ⊗ R_ji` for `Re z_ij > 0`. -/
abbrev Amp : Type u := (i j : 𝕍) → 0 < (T.z i - T.z j).re → T.space i j ⊗[R] T.space j i

/-- The component of `d B_ik` at the fans `J⁺ = {i, m, k}`, `J⁻ = {k, i}`. -/
noncomputable def dPlus (i m k : 𝕍) :
    T.space i k ⊗[R] T.space k i →ₗ[R] (T.space i m ⊗[R] T.space m k) ⊗[R] T.space k i :=
  (T.con i m k).rTensor _

/-- The component of `d B_ik` at the fans `J⁺ = {i, k}`, `J⁻ = {k, m, i}`; the differential passes `R_ik`. -/
noncomputable def dMinus (i m k : 𝕍) :
    T.space i k ⊗[R] T.space k i →ₗ[R] T.space i k ⊗[R] (T.space k m ⊗[R] T.space m i) :=
  sg R (T.deg i k).negOnePow • (T.con k m i).lTensor _

/-- The factors of `B_im ⊗ B_mk` in the order `(R_im ⊗ R_mk) ⊗ (R_km ⊗ R_mi)`; the factor in `R_mi` passes `B_mk`. -/
noncomputable def reorder (i m k : 𝕍) :
    (T.space i m ⊗[R] T.space m i) ⊗[R] (T.space m k ⊗[R] T.space k m) →ₗ[R]
      (T.space i m ⊗[R] T.space m k) ⊗[R] (T.space k m ⊗[R] T.space m i) :=
  sg R (T.deg m i * (T.deg m k + T.deg k m)).negOnePow •
    ((TensorProduct.comm R _ _).toLinearMap.lTensor _ ∘ₗ
      (TensorProduct.tensorTensorTensorComm R _ _ _ _).toLinearMap)

/-- The component of `B_im · B_mk` at the fans `J⁺ = {i, m, k}`, `J⁻ = {k, i}`: the positive fans are joined at `m`,
and `m` disappears from the negative side. -/
noncomputable def mulPlus (i m k : 𝕍) :
    (T.space i m ⊗[R] T.space m i) ⊗[R] (T.space m k ⊗[R] T.space k m) →ₗ[R]
      (T.space i m ⊗[R] T.space m k) ⊗[R] T.space k i :=
  (T.fuse k m i).lTensor _ ∘ₗ reorder T i m k

/-- The component of `B_im · B_mk` at the fans `J⁺ = {i, k}`, `J⁻ = {k, m, i}`. -/
noncomputable def mulMinus (i m k : 𝕍) :
    (T.space i m ⊗[R] T.space m i) ⊗[R] (T.space m k ⊗[R] T.space k m) →ₗ[R]
      T.space i k ⊗[R] (T.space k m ⊗[R] T.space m i) :=
  (T.fuse i m k).rTensor _ ∘ₗ reorder T i m k

lemma mulPlus_apply (i m k : 𝕍) (w) :
    mulPlus T i m k w = (T.fuse k m i).lTensor _ (reorder T i m k w) := rfl

lemma mulMinus_apply (i m k : 𝕍) (w) :
    mulMinus T i m k w = (T.fuse i m k).rTensor _ (reorder T i m k w) := rfl

/-- **The Maurer-Cartan equation** `η d B + B · B = 0` for an interface amplitude with the Chan-Paton spaces of the
identity, GMW (6.7).  There are two kinds of components: `m` stands on the positive side, or on the negative side.
`η = ±1` is the relative sign of the two kinds of webs, which is a matter of convention. -/
def IsMC (η : ℤˣ) (B : Amp T) : Prop :=
  ∀ i m k (h₁ : 0 < (T.z i - T.z m).re) (h₂ : 0 < (T.z m - T.z k).re) (h : 0 < (T.z i - T.z k).re),
    (IsFan T.z i [m, k] → sg R η • dPlus T i m k (B i k h) + mulPlus T i m k (B i m h₁ ⊗ₜ B m k h₂) = 0) ∧
    (Rot.IsNegFan T.z k [m, i] → sg R η • dMinus T i m k (B i k h) + mulMinus T i m k (B i m h₁ ⊗ₜ B m k h₂) = 0)

/-- **Morphisms** of degree `0` between two interfaces with the Chan-Paton spaces of the identity: `C_ij` has no part
of degree `0` for `i ≠ j` (`iface_degree`), so a morphism is a family of numbers `g_i`; it is closed if
`g_i B'_ij = B_ij g_j`.  There is no part of degree `-1`, so no morphism `≠ 0` is homotopic to `0`. -/
def IsMorphism (B B' : Amp T) (g : 𝕍 → R) : Prop :=
  ∀ i j h, g i • B' i j h = g j • B i j h

/-- **Equivalent amplitudes**: there are mutually inverse morphisms. -/
def Equivalent (B B' : Amp T) : Prop :=
  ∃ g g' : 𝕍 → R, IsMorphism T B B' g ∧ IsMorphism T B' B g' ∧ ∀ i, g i * g' i = 1

end

end Thimbles.Model

namespace Thimbles.Rot

variable {R : Type u} [CommRing R] {N : ℕ} {θ : ℝ} {i j m k : Fin N}

/-! ### The product in `T^N` -/

/-- **In `T^N` the product `R_am ⊗ R_mc → R_ac` is the multiplication of `R`**, with the sign `+`, whenever `m`
disappears (`{c, m, a}` is a cyclic fan). -/
lemma fuse_tN (θ : ℝ) {a m c : Fin N} (h : IsCyclicFan (vac θ N) c m a) (x y : R) :
    (tN R θ N).fuse a m c (x ⊗ₜ[R] y : R ⊗[R] R) = x * y := by
  have aux : ∀ (n : ℤˣ) (β : R ⊗[R] (R ⊗[R] R)) (s : ℤˣ), n * s = 1 →
      β = s • ((1 : R) ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (1 : R))) →
      n • contract₂ (LinearMap.mul R R y) (LinearMap.mul R R x) β = x * y := by
    intro n β s hs hβ
    rw [hβ, map_zsmul_unit, smul_smul, hs, one_smul]
    refine (contract₂_tmul (R := R) _ _ (1 : R) (1 : R) (1 : R)).trans ?_
    simp [mul_comm]
  have hrot : rot (R := R) R R R ((1 : R) ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (1 : R))) = (1 : R) ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (1 : R)) :=
    rot_tmul _ _ _
  have hs : ∀ i j k : Fin N, srot (repN R N) i j k ((1 : R) ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (1 : R)) : R ⊗[R] (R ⊗[R] R)) =
      (cdeg i j * (cdeg j k + cdeg k i)).negOnePow • ((1 : R) ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (1 : R)) : R ⊗[R] (R ⊗[R] R)) := by
    intro i j k
    exact congrArg ((cdeg i j * (cdeg j k + cdeg k i)).negOnePow • ·) hrot
  have hβ1 : c < m → m < a → (tN R θ N).β c m a =
      ((1 : R) ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (1 : R)) : R ⊗[R] (R ⊗[R] R)) := fun h1 h2 => ite_eq_left ⟨h1, h2⟩
  have hβ2 : m < a → a < c → (tN R θ N).β c m a = srot (repN R N) a c m (srot (repN R N) m a c
      ((1 : R) ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (1 : R)) : R ⊗[R] (R ⊗[R] R))) := fun h1 h2 =>
    (ite_eq_right (by omega)).trans (ite_eq_left ⟨h1, h2⟩)
  have hβ3 : a < c → c < m → (tN R θ N).β c m a = srot (repN R N) a c m
      ((1 : R) ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (1 : R)) : R ⊗[R] (R ⊗[R] R)) := fun h1 h2 =>
    (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_left ⟨h1, h2⟩))
  change (cdeg a m).negOnePow • contract₂ (LinearMap.mul R R y) (LinearMap.mul R R x) ((tN R θ N).β c m a) = x * y
  rcases cyclic_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine aux _ _ 1 ?_ ?_
    · rw [cdeg_of_gt h2]; simp
    · rw [one_smul]; exact hβ1 h1 h2
  · refine aux _ _ 1 ?_ ?_
    · rw [cdeg_of_gt h1]; simp
    · refine (hβ2 h1 h2).trans ((congrArg (srot (repN R N) a c m) (hs m a c)).trans ?_)
      refine (map_zsmul_unit (srot (repN R N) a c m) _ _).trans ((congrArg _ (hs a c m)).trans ?_)
      rw [cdeg_of_lt h1, cdeg_of_lt h2, cdeg_of_gt (h1.trans h2)]
      refine (smul_smul _ _ ((1 : R) ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (1 : R)) : R ⊗[R] (R ⊗[R] R))).trans ?_
      exact congrArg (· • _) (by decide)
  · refine aux _ _ (-1) ?_ ?_
    · rw [cdeg_of_lt (h1.trans h2)]; simp
    · refine (hβ3 h1 h2).trans ((hs a c m).trans ?_)
      rw [cdeg_of_lt h1, cdeg_of_lt h2, cdeg_of_gt (h1.trans h2)]
      exact congrArg (· • _) (by decide)

/-! ### The degrees `1` and `2` -/

/-- The fans of `C_ij` of degree `1`: only `({i, j}, {j, i})`.  So `Amp` contains all elements of degree `1`. -/
theorem iface_degree_one (hθ : SmallAngle θ N) (hij : pos i < pos j) (x : IfaceIdx (tN R θ N) i j 1) :
    x.1 = ([j], [i]) := by
  obtain ⟨h1, h2, h3, h4⟩ := iface_hyp (R := R) hθ hij
  have e := ifaceSub (lineN R hθ) (lineM R hθ) h1 h2 h3 h4 (p := 1) (r := 0) rfl
  have hE : ∀ x : IfaceIdx (tN R θ N) i j 1, inner x.1.1 ∪ inner x.1.2 = ∅ := fun x => by
    have h5 := (ifaceSub (lineN R hθ) (lineM R hθ) h1 h2 h3 h4 (p := 1) (r := 0) rfl x).2.2
    exact Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp h5)
  obtain ⟨h6, h7⟩ := Finset.union_eq_empty.mp (hE x)
  refine Prod.ext ?_ ?_
  · rw [← (lineN R hθ).fanList_inner h1 x.2.1.1 x.2.1.2, h6]
    have h8 : listOf (lineN R hθ).f_inj ∅ = [] := List.toFinset_eq_empty_iff _ |>.mp (listOf_toFinset _ _)
    rw [LineData.fanList, h8]; rfl
  · rw [← (lineM R hθ).fanList_inner h2 (isNegFan_iff.mp x.2.2.1.1) x.2.2.1.2, h7]
    have h8 : listOf (lineM R hθ).f_inj ∅ = [] := List.toFinset_eq_empty_iff _ |>.mp (listOf_toFinset _ _)
    rw [LineData.fanList, h8]; rfl

/-- The fans of `C_ik` of degree `2`: `({i, m, k}, {k, i})` with `m` lower, and `({i, k}, {k, m, i})` with `m` upper,
`m` between `i` and `k`.  So `IsMC` contains all components of the equation. -/
theorem iface_degree_two (hθ : SmallAngle θ N) (hik : pos i < pos k) (x : IfaceIdx (tN R θ N) i k 2) :
    ∃ m, pos i < pos m ∧ pos m < pos k ∧
      ((Lower m ∧ x.1 = ([m, k], [i])) ∨ (¬ Lower m ∧ x.1 = ([k], [m, i]))) := by
  obtain ⟨h1, h2, h3, h4⟩ := iface_hyp (R := R) hθ hik
  have h5 := (ifaceSub (lineN R hθ) (lineM R hθ) h1 h2 h3 h4 (p := 2) (r := 1) rfl x).2
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp (Nat.cast_eq_one.mp h5.2)
  have hm' : inner x.1.1 ∪ inner x.1.2 = {m} := hm
  have hmid : m ∈ middle (lineN R hθ) (lineM R hθ) i k := h5.1 (hm ▸ Finset.mem_singleton_self m)
  obtain ⟨h6, h7⟩ := (mem_middle hθ).mp hmid
  have hA := (lineN R hθ).inner_sub x.2.1.1 x.2.1.2
  have hB := (lineM R hθ).inner_sub (isNegFan_iff.mp x.2.2.1.1) x.2.2.1.2
  have hs : ∀ (f : Fin N → ℤ) (hf : Function.Injective f) (m : Fin N), listOf hf {m} = [m] := fun f hf m =>
    eq_of_toFinset (f := f) (listOf_pairwise hf _) (List.pairwise_singleton _ _) (by
      rw [listOf_toFinset]; simp)
  have hs0 : ∀ (f : Fin N → ℤ) (hf : Function.Injective f), listOf hf ∅ = [] := fun f hf =>
    (List.toFinset_eq_empty_iff _).mp (listOf_toFinset _ _)
  have hx1 := (lineN R hθ).fanList_inner h1 x.2.1.1 x.2.1.2
  have hx2 := (lineM R hθ).fanList_inner h2 (isNegFan_iff.mp x.2.2.1.1) x.2.2.1.2
  have hsub1 : inner x.1.1 ⊆ {m} := hm' ▸ Finset.subset_union_left
  have hsub2 : inner x.1.2 ⊆ {m} := hm' ▸ Finset.subset_union_right
  refine ⟨m, h6, h7, ?_⟩
  by_cases hl : Lower m
  · have e2 : inner x.1.2 = ∅ := by
      rcases Finset.subset_singleton_iff.mp hsub2 with h | h
      · exact h
      · exact absurd hl ((lineM R hθ).mem_between.mp (hB (h ▸ Finset.mem_singleton_self m))).2.2
    have e1 : inner x.1.1 = {m} := by rw [e2, Finset.union_empty] at hm'; exact hm'
    refine Or.inl ⟨hl, Prod.ext ?_ ?_⟩
    · rw [← hx1, e1, LineData.fanList, hs]; rfl
    · rw [← hx2, e2, LineData.fanList, hs0]; rfl
  · have e1 : inner x.1.1 = ∅ := by
      rcases Finset.subset_singleton_iff.mp hsub1 with h | h
      · exact h
      · exact absurd ((lineN R hθ).mem_between.mp (hA (h ▸ Finset.mem_singleton_self m))).2.2 hl
    have e2 : inner x.1.2 = {m} := by rw [e1, Finset.empty_union] at hm'; exact hm'
    refine Or.inr ⟨hl, Prod.ext ?_ ?_⟩
    · rw [← hx1, e1, LineData.fanList, hs0]; rfl
    · rw [← hx2, e2, LineData.fanList, hs]; rfl

/-! ### The equation in numbers -/

lemma re_pos_pos (hθ : SmallAngle θ N) : 0 < ((tN R θ N).z i - (tN R θ N).z j).re ↔ pos i < pos j :=
  (re_pos_iff hθ).trans step_iff_pos

/-- The number `n_ij` of the component `B_ij ∈ R ⊗ R ≅ R`. -/
noncomputable def num (B : Amp (tN R θ N)) (i j : Fin N) (h : 0 < ((tN R θ N).z i - (tN R θ N).z j).re) : R :=
  TensorProduct.lid R R (B i j h)

/-- The sign at the vacuum `m`. -/
def eps (m : Fin N) : ℤˣ := if Lower m then -1 else 1

lemma index_facts (h1 : pos i < pos m) (h2 : pos m < pos k) :
    (Lower m → cdeg m i = if Lower i then 0 else 1) ∧ (Lower m → signC i m k = if Lower i then 1 else -1) ∧
    (¬ Lower m → cdeg m i = if Lower i then 0 else 1) ∧ (¬ Lower m → signC k m i = 1) ∧
    (¬ Lower m → cdeg i k = if Lower i then 1 else 0) := by
  have := i.2
  have := m.2
  have := k.2
  have hi := pos_cases i
  have hm := pos_cases m
  have hk := pos_cases k
  unfold cdeg signC
  by_cases hl : Lower i <;> simp only [hl, ite_true, ite_false] <;> unfold Lower at hl ⊢ <;>
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    split_ifs <;> first | rfl | (exfalso; omega)

lemma isFan_middle (hθ : SmallAngle θ N) (h1 : pos i < pos m) (h2 : pos m < pos k) :
    IsFan (tN R θ N).z i [m, k] ↔ Lower m := by
  have h3 : IsFan (tN R θ N).z i [m, k] ↔ Mono (fun m => (pos m : ℤ)) Lower i [m, k] := isFan_pos_iff hθ
  rw [h3, mono_cons_cons, mono_single]
  have h4 : (pos i : ℤ) < pos m := Nat.cast_lt.mpr h1
  have h5 : (pos m : ℤ) < pos k := Nat.cast_lt.mpr h2
  tauto

lemma isNegFan_middle (hθ : SmallAngle θ N) (h1 : pos i < pos m) (h2 : pos m < pos k) :
    IsNegFan (tN R θ N).z k [m, i] ↔ ¬ Lower m := by
  have h3 : IsNegFan (tN R θ N).z k [m, i] ↔ Mono (fun m => -(pos m : ℤ)) (fun m => ¬ Lower m) k [m, i] :=
    isNegFan_pos_iff hθ
  rw [h3, mono_cons_cons, mono_single]
  have h4 : -(pos m : ℤ) < -(pos i : ℤ) := neg_lt_neg (Nat.cast_lt.mpr h1)
  have h5 : -(pos k : ℤ) < -(pos m : ℤ) := neg_lt_neg (Nat.cast_lt.mpr h2)
  tauto

lemma sg_mul (s t : ℤˣ) : sg R (s * t) = sg R s * sg R t := by simp [sg]

lemma sg_smul (s : ℤˣ) (x : R) : s • x = sg R s * x := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [sg]

lemma sg_sq (s : ℤˣ) : sg R s * sg R s = 1 := by rw [← sg_mul, Int.units_mul_self]; simp [sg]

/-- A linear function on `R ⊗ R` is a multiple of the product. -/
lemma lin_val (f : R ⊗[R] R →ₗ[R] R) (x : R ⊗[R] R) :
    f x = TensorProduct.lid R R x * f ((1 : R) ⊗ₜ[R] (1 : R)) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, add_mul, hx, hy]
  | tmul a b =>
    have h : a ⊗ₜ[R] b = (a * b) • ((1 : R) ⊗ₜ[R] (1 : R)) := by
      rw [mul_smul, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    rw [h, map_smul, map_smul]; simp

lemma bilin_val (f : (R ⊗[R] R) ⊗[R] (R ⊗[R] R) →ₗ[R] R) (x y : R ⊗[R] R) :
    f (x ⊗ₜ[R] y) = TensorProduct.lid R R x * TensorProduct.lid R R y *
      f (((1 : R) ⊗ₜ[R] (1 : R)) ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (1 : R))) := by
  have h1 := lin_val (f ∘ₗ (TensorProduct.mk R _ _).flip y) x
  have h2 := lin_val (f ∘ₗ TensorProduct.mk R _ _ ((1 : R) ⊗ₜ[R] (1 : R))) y
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply] at h1 h2
  rw [h1, h2, mul_assoc]

/-- `(R ⊗ R) ⊗ R ≅ R`. -/
noncomputable def E₁ (R : Type u) [CommRing R] : (R ⊗[R] R) ⊗[R] R ≃ₗ[R] R :=
  (TensorProduct.congr (TensorProduct.lid R R) (LinearEquiv.refl R R)).trans (TensorProduct.lid R R)

/-- `R ⊗ (R ⊗ R) ≅ R`. -/
noncomputable def E₂ (R : Type u) [CommRing R] : R ⊗[R] (R ⊗[R] R) ≃ₗ[R] R :=
  (TensorProduct.lid R _).trans (TensorProduct.lid R R)

lemma E₁_tmul (x : R ⊗[R] R) (c : R) : E₁ R (x ⊗ₜ[R] c) = TensorProduct.lid R R x * c := by simp [E₁]
lemma E₂_tmul (c : R) (x : R ⊗[R] R) : E₂ R (c ⊗ₜ[R] x) = c * TensorProduct.lid R R x := by simp [E₂]

lemma lid_con (θ : ℝ) {i m j : Fin N} (h : IsCyclicFan (vac θ N) i m j) :
    TensorProduct.lid R R ((tN R θ N).con i m j (1 : R)) = sg R (signC i m j) := by
  refine (congrArg _ (con_tN_all θ h (1 : R))).trans ?_
  rw [map_zsmul_unit, sg_smul]; simp

lemma dPlus_num (hθ : SmallAngle θ N) (h1 : pos i < pos m) (h2 : pos m < pos k) (hl : Lower m) (x : R ⊗[R] R) :
    E₁ R (dPlus (tN R θ N) i m k x) = TensorProduct.lid R R x * sg R (if Lower i then 1 else -1) := by
  have hc : IsCyclicFan (vac θ N) i m k := ((isFan_middle (R := R) hθ h1 h2).mpr hl).cyclic
  refine (lin_val ((E₁ R).toLinearMap ∘ₗ (dPlus (tN R θ N) i m k :
    R ⊗[R] R →ₗ[R] (R ⊗[R] R) ⊗[R] R)) x).trans (congrArg _ ?_)
  refine (E₁_tmul ((tN R θ N).con i m k (1 : R)) 1).trans ?_
  rw [mul_one, ← (index_facts h1 h2).2.1 hl]
  exact lid_con θ hc

lemma dMinus_num (hθ : SmallAngle θ N) (h1 : pos i < pos m) (h2 : pos m < pos k) (hl : ¬ Lower m) (x : R ⊗[R] R) :
    E₂ R (dMinus (tN R θ N) i m k x) = TensorProduct.lid R R x * sg R (-(if Lower i then 1 else -1)) := by
  have hc : IsCyclicFan (vac θ N) k m i :=
    isCyclicFan_neg.mp (isNegFan_iff.mp ((isNegFan_middle (R := R) hθ h1 h2).mpr hl)).cyclic
  have hs : -(if Lower i then (1 : ℤˣ) else -1) = (cdeg i k).negOnePow := by
    rw [(index_facts h1 h2).2.2.2.2 hl]
    split_ifs <;> simp
  refine (lin_val ((E₂ R).toLinearMap ∘ₗ (dMinus (tN R θ N) i m k :
    R ⊗[R] R →ₗ[R] R ⊗[R] (R ⊗[R] R))) x).trans (congrArg _ ?_)
  change E₂ R (sg R (cdeg i k).negOnePow • ((1 : R) ⊗ₜ[R] (tN R θ N).con k m i (1 : R))) = _
  refine (map_smul (E₂ R) _ _).trans ?_
  rw [hs, smul_eq_mul]
  refine (congrArg _ (E₂_tmul 1 ((tN R θ N).con k m i (1 : R)))).trans ?_
  have h3 : TensorProduct.lid R R ((tN R θ N).con k m i (1 : R)) = 1 := by
    refine (lid_con θ hc).trans ?_
    rw [(index_facts h1 h2).2.2.2.1 hl]; simp [sg]
  refine (congrArg (fun w => sg R (cdeg i k).negOnePow * (1 * w)) h3).trans ?_
  rw [mul_one, mul_one]

lemma reorder_one (h1 : pos i < pos m) (h2 : pos m < pos k) :
    reorder (tN R θ N) i m k (((1 : R) ⊗ₜ[R] (1 : R) : R ⊗[R] R) ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (1 : R) : R ⊗[R] R)) =
      sg R (if Lower i then 1 else -1) •
        ((((1 : R) ⊗ₜ[R] (1 : R)) ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (1 : R))) : (R ⊗[R] R) ⊗[R] (R ⊗[R] R)) := by
  have h4 : (cdeg m i * (cdeg m k + cdeg k m)).negOnePow = if Lower i then (1 : ℤˣ) else -1 := by
    have h3 : cdeg m i = if Lower i then 0 else 1 := by
      by_cases hl : Lower m
      · exact (index_facts h1 h2).1 hl
      · exact (index_facts h1 h2).2.2.1 hl
    rw [cdeg_add m k (by rintro rfl; exact lt_irrefl _ h2), mul_one, h3]
    split_ifs <;> simp
  rw [← h4]; rfl

lemma mulPlus_num (hθ : SmallAngle θ N) (h1 : pos i < pos m) (h2 : pos m < pos k) (hl : Lower m) (x y : R ⊗[R] R) :
    E₁ R (mulPlus (tN R θ N) i m k (x ⊗ₜ[R] y)) = TensorProduct.lid R R x * TensorProduct.lid R R y *
      sg R (if Lower i then 1 else -1) := by
  have hc : IsCyclicFan (vac θ N) i m k := ((isFan_middle (R := R) hθ h1 h2).mpr hl).cyclic
  refine (bilin_val ((E₁ R).toLinearMap ∘ₗ (mulPlus (tN R θ N) i m k :
    (R ⊗[R] R) ⊗[R] (R ⊗[R] R) →ₗ[R] (R ⊗[R] R) ⊗[R] R)) x y).trans (congrArg _ ?_)
  refine (congrArg (E₁ R) (mulPlus_apply (tN R θ N) i m k
    (((1 : R) ⊗ₜ[R] (1 : R) : R ⊗[R] R) ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (1 : R) : R ⊗[R] R)))).trans ?_
  refine (congrArg (fun w => E₁ R (((tN R θ N).fuse k m i).lTensor (R ⊗[R] R) w))
    (reorder_one (R := R) (θ := θ) h1 h2)).trans ?_
  refine (congrArg (E₁ R) (map_smul (((tN R θ N).fuse k m i).lTensor (R ⊗[R] R)) _ _)).trans ?_
  refine (map_smul (E₁ R) _ _).trans ?_
  refine (congrArg _ (E₁_tmul (R := R) ((1 : R) ⊗ₜ[R] (1 : R))
    ((tN R θ N).fuse k m i ((1 : R) ⊗ₜ[R] (1 : R) : R ⊗[R] R)))).trans ?_
  refine (congrArg (fun w : R => sg R (if Lower i then 1 else -1) •
    (TensorProduct.lid R R ((1 : R) ⊗ₜ[R] (1 : R)) * w)) (fuse_tN θ hc (1 : R) 1)).trans ?_
  simp

lemma mulMinus_num (hθ : SmallAngle θ N) (h1 : pos i < pos m) (h2 : pos m < pos k) (hl : ¬ Lower m)
    (x y : R ⊗[R] R) :
    E₂ R (mulMinus (tN R θ N) i m k (x ⊗ₜ[R] y)) = TensorProduct.lid R R x * TensorProduct.lid R R y *
      sg R (if Lower i then 1 else -1) := by
  have hc : IsCyclicFan (vac θ N) k m i :=
    isCyclicFan_neg.mp (isNegFan_iff.mp ((isNegFan_middle (R := R) hθ h1 h2).mpr hl)).cyclic
  refine (bilin_val ((E₂ R).toLinearMap ∘ₗ (mulMinus (tN R θ N) i m k :
    (R ⊗[R] R) ⊗[R] (R ⊗[R] R) →ₗ[R] R ⊗[R] (R ⊗[R] R))) x y).trans (congrArg _ ?_)
  refine (congrArg (E₂ R) (mulMinus_apply (tN R θ N) i m k
    (((1 : R) ⊗ₜ[R] (1 : R) : R ⊗[R] R) ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (1 : R) : R ⊗[R] R)))).trans ?_
  refine (congrArg (fun w => E₂ R (((tN R θ N).fuse i m k).rTensor (R ⊗[R] R) w))
    (reorder_one (R := R) (θ := θ) h1 h2)).trans ?_
  refine (congrArg (E₂ R) (map_smul (((tN R θ N).fuse i m k).rTensor (R ⊗[R] R)) _ _)).trans ?_
  refine (map_smul (E₂ R) _ _).trans ?_
  refine (congrArg _ (E₂_tmul (R := R) ((tN R θ N).fuse i m k ((1 : R) ⊗ₜ[R] (1 : R) : R ⊗[R] R))
    ((1 : R) ⊗ₜ[R] (1 : R)))).trans ?_
  refine (congrArg (fun w : R => sg R (if Lower i then 1 else -1) •
    (w * TensorProduct.lid R R ((1 : R) ⊗ₜ[R] (1 : R)))) (fuse_tN θ hc (1 : R) 1)).trans ?_
  simp

/-- **The Maurer-Cartan equation of `T^N` in numbers.** -/
theorem isMC_iff (hθ : SmallAngle θ N) (η : ℤˣ) (B : Amp (tN R θ N)) :
    IsMC (tN R θ N) η B ↔ ∀ i m k (h1 : pos i < pos m) (h2 : pos m < pos k),
      num B i k ((re_pos_pos hθ).mpr (h1.trans h2)) = (η * eps m) •
        (num B i m ((re_pos_pos hθ).mpr h1) * num B m k ((re_pos_pos hθ).mpr h2)) := by
  have key : ∀ (η s : ℤˣ) (x y : R), sg R η * (x * sg R s) + y * sg R s = 0 ↔ x = (η * -1) • y := by
    intro η s x y
    have hH := sg_sq (R := R) η
    have hS := sg_sq (R := R) s
    rw [sg_smul, sg_mul, show sg R (-1) = -1 by simp [sg]]
    constructor <;> intro h
    · linear_combination sg R η * sg R s * h - x * sg R s * sg R s * hH - (x + sg R η * y) * hS
    · linear_combination sg R η * sg R s * h - sg R s * y * hH
  have key' : ∀ (η s : ℤˣ) (x y : R), sg R η * (x * sg R (-s)) + y * sg R s = 0 ↔ x = (η * 1) • y := by
    intro η s x y
    have hH := sg_sq (R := R) η
    have hS := sg_sq (R := R) s
    rw [sg_smul, mul_one, show sg R (-s) = -sg R s by simp [sg]]
    constructor <;> intro h
    · linear_combination -sg R η * sg R s * h - x * sg R s * sg R s * hH - (x - sg R η * y) * hS
    · linear_combination -sg R η * sg R s * h - sg R s * y * hH
  have hP : ∀ i m k (h1 : pos i < pos m) (h2 : pos m < pos k), Lower m →
      ((sg R η • dPlus (tN R θ N) i m k (B i k ((re_pos_pos hθ).mpr (h1.trans h2))) + mulPlus (tN R θ N) i m k
        (B i m ((re_pos_pos hθ).mpr h1) ⊗ₜ B m k ((re_pos_pos hθ).mpr h2)) = 0) ↔
      num B i k ((re_pos_pos hθ).mpr (h1.trans h2)) = (η * eps m) •
        (num B i m ((re_pos_pos hθ).mpr h1) * num B m k ((re_pos_pos hθ).mpr h2))) := by
    intro i m k h1 h2 hl
    have e1 := dPlus_num hθ h1 h2 hl (B i k ((re_pos_pos hθ).mpr (h1.trans h2)))
    have e2 := mulPlus_num hθ h1 h2 hl (B i m ((re_pos_pos hθ).mpr h1)) (B m k ((re_pos_pos hθ).mpr h2))
    have e3 : eps m = -1 := ite_eq_left hl
    rw [e3]
    refine Iff.trans ?_ (key η (if Lower i then 1 else -1) _ _)
    refine (LinearEquiv.map_eq_zero_iff (E₁ R)).symm.trans (Eq.congr ?_ rfl)
    exact (map_add (E₁ R) _ _).trans (congrArg₂ (· + ·) ((map_smul (E₁ R) _ _).trans (congrArg _ e1)) e2)
  have hM : ∀ i m k (h1 : pos i < pos m) (h2 : pos m < pos k), ¬ Lower m →
      ((sg R η • dMinus (tN R θ N) i m k (B i k ((re_pos_pos hθ).mpr (h1.trans h2))) + mulMinus (tN R θ N) i m k
        (B i m ((re_pos_pos hθ).mpr h1) ⊗ₜ B m k ((re_pos_pos hθ).mpr h2)) = 0) ↔
      num B i k ((re_pos_pos hθ).mpr (h1.trans h2)) = (η * eps m) •
        (num B i m ((re_pos_pos hθ).mpr h1) * num B m k ((re_pos_pos hθ).mpr h2))) := by
    intro i m k h1 h2 hl
    have e1 := dMinus_num hθ h1 h2 hl (B i k ((re_pos_pos hθ).mpr (h1.trans h2)))
    have e2 := mulMinus_num hθ h1 h2 hl (B i m ((re_pos_pos hθ).mpr h1)) (B m k ((re_pos_pos hθ).mpr h2))
    have e3 : eps m = 1 := ite_eq_right hl
    rw [e3]
    refine Iff.trans ?_ (key' η (if Lower i then 1 else -1) _ _)
    refine (LinearEquiv.map_eq_zero_iff (E₂ R)).symm.trans (Eq.congr ?_ rfl)
    exact (map_add (E₂ R) _ _).trans (congrArg₂ (· + ·) ((map_smul (E₂ R) _ _).trans (congrArg _ e1)) e2)
  constructor
  · intro h i m k h1 h2
    have h3 := h i m k ((re_pos_pos hθ).mpr h1) ((re_pos_pos hθ).mpr h2) ((re_pos_pos hθ).mpr (h1.trans h2))
    by_cases hl : Lower m
    · exact (hP i m k h1 h2 hl).mp (h3.1 ((isFan_middle hθ h1 h2).mpr hl))
    · exact (hM i m k h1 h2 hl).mp (h3.2 ((isNegFan_middle hθ h1 h2).mpr hl))
  · intro h i m k h1 h2 h3
    have h1' := (re_pos_pos hθ).mp h1
    have h2' := (re_pos_pos hθ).mp h2
    exact ⟨fun hf => (hP i m k h1' h2' ((isFan_middle hθ h1' h2').mp hf)).mpr (h i m k h1' h2'),
      fun hf => (hM i m k h1' h2' ((isNegFan_middle hθ h1' h2').mp hf)).mpr (h i m k h1' h2')⟩

end Thimbles.Rot
