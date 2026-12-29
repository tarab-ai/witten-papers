-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProj.Pairing

/-!
# Products of vectors and the splitting relations

* `Rel l`: the submodule of `Lam l = ⋀^h₁ V ⊗ … ⊗ ⋀^hₘ V` that is spanned by the images of all
  cuts `Lam l' → Lam l` (relation (R1) of the paper);
* `pre β m : V^{⊗m} ⊗ Lam l → Frm`, `v₁ ⊗ … ⊗ vₘ ⊗ z ↦ v₁ ⋯ vₘ • β z`: multiplication of linear
  forms;
* `ker_pre_le`: for `β` given by a basis, the kernel of `pre β m` is contained in the splitting
  relations (that is, `V^{⊗m}` modulo the images of `⋀²` is `Sym^m`).
-/

universe u

open MvPolynomial Thimbles
open scoped TensorProduct

namespace ThimblesProj

section defs
variable (R : Type u) [CommRing R] (N : ℕ)

/-- `Lam l = ⋀^h₁ V ⊗ (⋀^h₂ V ⊗ (… ⊗ (⋀^hₘ V ⊗ R)))`, `V = R^N`. -/
noncomputable abbrev LamN (l : List ℕ) := Lam R (Fin N → R) l

/-- The splitting relations in `Lam l`: the sum of the images of all maps
`id ⊗ comul a b ⊗ id : Lam (…, a+b, …) → Lam (…, a, b, …) = Lam l`. -/
noncomputable def Rel (l : List ℕ) : Submodule R (LamN R N l) :=
  ⨆ (l' : List ℕ) (c : Cut l' l), LinearMap.range (c.map R (Fin N → R))

/-- A vector as a linear form: `v ↦ ∑ v_i x_i`, on `⋀^1 V`. -/
noncomputable def lin : ⋀[R]^1 (Fin N → R) →ₗ[R] Pol R N :=
  ∑ i, (LinearMap.toSpanSingleton R (Pol R N) (X i)) ∘ₗ
    (LinearMap.proj i ∘ₗ (exteriorPower.oneEquiv R (Fin N → R)).toLinearMap)

end defs

variable {R : Type u} [CommRing R] {N : ℕ}

/-! ### Working with `Lam (h :: l) = ⋀^h V ⊗ Lam l` -/

/-- The tensor `v ⊗ z`, `v ∈ ⋀^h V`, `z ∈ Lam l`, as an element of `Lam (h :: l)`. -/
noncomputable def tcons {h : ℕ} {l : List ℕ} :
    ⋀[R]^h (Fin N → R) →ₗ[R] LamN R N l →ₗ[R] LamN R N (h :: l) :=
  TensorProduct.mk R (⋀[R]^h (Fin N → R)) (LamN R N l)

/-- A bilinear map as a linear map on `Lam (h :: l) = ⋀^h V ⊗ Lam l`. -/
noncomputable def lcons {h : ℕ} {l : List ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (f : ⋀[R]^h (Fin N → R) →ₗ[R] LamN R N l →ₗ[R] M) : LamN R N (h :: l) →ₗ[R] M :=
  (TensorProduct.lift f : ⋀[R]^h (Fin N → R) ⊗[R] LamN R N l →ₗ[R] M)

lemma lcons_tcons {h : ℕ} {l : List ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (f : ⋀[R]^h (Fin N → R) →ₗ[R] LamN R N l →ₗ[R] M) (v : ⋀[R]^h (Fin N → R)) (z : LamN R N l) :
    lcons f (tcons v z) = f v z := TensorProduct.lift.tmul _ _

@[elab_as_elim]
lemma cons_induction {h : ℕ} {l : List ℕ} {motive : LamN R N (h :: l) → Prop}
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (tmul : ∀ v z, motive (tcons v z)) (x : LamN R N (h :: l)) : motive x := by
  have key : ∀ x : ⋀[R]^h (Fin N → R) ⊗[R] LamN R N l, motive x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => exact add x y hx hy
    | tmul v z => exact tmul v z
  exact key x

lemma map_there (h : ℕ) {l l' : List ℕ} (c : Cut l' l) (v : ⋀[R]^h (Fin N → R))
    (z : LamN R N l') : (Cut.there h c).map R (Fin N → R) (tcons v z) =
      tcons v (c.map R (Fin N → R) z) := LinearMap.lTensor_tmul _ _ _ _

/-- `y ⊗ y' ↦ y ⊗ (y' ⊗ z)`. -/
noncomputable def two {a b : ℕ} {s : List ℕ} (z : LamN R N s) :
    ⋀[R]^a (Fin N → R) ⊗[R] ⋀[R]^b (Fin N → R) →ₗ[R] LamN R N (a :: b :: s) :=
  TensorProduct.lift (LinearMap.mk₂ R (fun y y' => tcons y (tcons y' z))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp))

lemma two_tmul {a b : ℕ} {s : List ℕ} (z : LamN R N s) (y : ⋀[R]^a (Fin N → R))
    (y' : ⋀[R]^b (Fin N → R)) : two z (y ⊗ₜ y') = tcons y (tcons y' z) := by simp [two]

lemma map_here (a b : ℕ) (s : List ℕ) (x : ⋀[R]^(a + b) (Fin N → R)) (z : LamN R N s) :
    (Cut.here a b s).map R (Fin N → R) (tcons x z) = two z (comul R _ a b x) := by
  refine Eq.trans (b := TensorProduct.assoc R (⋀[R]^a (Fin N → R)) (⋀[R]^b (Fin N → R))
    (LamN R N s) (comul R _ a b x ⊗ₜ z)) rfl ?_
  generalize comul R (Fin N → R) a b x = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [TensorProduct.add_tmul, map_add, hx, hy, map_add]; rfl
  | tmul y y' => rw [two_tmul]; rfl

/-! ### The relations -/

lemma cut_mem_rel {l l' : List ℕ} (c : Cut l' l) (z : LamN R N l') :
    c.map R (Fin N → R) z ∈ Rel R N l :=
  Submodule.mem_iSup_of_mem l' (Submodule.mem_iSup_of_mem c ⟨z, rfl⟩)

lemma two_comul_mem_rel {a b : ℕ} {s : List ℕ} (x : ⋀[R]^(a + b) (Fin N → R)) (z : LamN R N s) :
    two z (comul R _ a b x) ∈ Rel R N (a :: b :: s) := by
  rw [← map_here]
  exact cut_mem_rel _ _

lemma rel_le {l : List ℕ} {P : Submodule R (LamN R N l)}
    (h : ∀ (l' : List ℕ) (c : Cut l' l) (z : LamN R N l'), c.map R (Fin N → R) z ∈ P) :
    Rel R N l ≤ P := by
  refine iSup_le fun l' => iSup_le fun c => ?_
  rintro _ ⟨z, rfl⟩
  exact h l' c z

/-- A relation stays a relation when one more factor is put in front. -/
lemma rel_there {h : ℕ} {l : List ℕ} (v : ⋀[R]^h (Fin N → R)) {z : LamN R N l}
    (hz : z ∈ Rel R N l) : tcons v z ∈ Rel R N (h :: l) := by
  have h1 : Rel R N l ≤ (Rel R N (h :: l)).comap (tcons v) := by
    refine rel_le fun l' c z => ?_
    rw [Submodule.mem_comap, ← map_there]
    exact cut_mem_rel _ _
  exact h1 hz

/-! ### Vectors as linear forms -/

lemma lin_apply (v : ⋀[R]^1 (Fin N → R)) :
    lin R N v = ∑ i, exteriorPower.oneEquiv R (Fin N → R) v i • (X i : Pol R N) := by
  simp [lin, LinearMap.sum_apply]

lemma pair_one (f : ℕ → Module.Dual R (Fin N → R)) (v : ⋀[R]^1 (Fin N → R)) :
    pair 1 f v = f 0 (exteriorPower.oneEquiv R (Fin N → R) v) := by
  have : pair 1 f = f 0 ∘ₗ (exteriorPower.oneEquiv R (Fin N → R)).toLinearMap := by
    apply exteriorPower.linearMap_ext
    ext v
    change pair 1 f (exteriorPower.ιMulti R 1 v) =
      f 0 (exteriorPower.oneEquiv R (Fin N → R) (exteriorPower.ιMulti R 1 v))
    rw [pair_ιMulti, exteriorPower.oneEquiv_ιMulti]
    simp
  rw [this]
  rfl

/-- The `i`-th coordinate on `⋀^1 V`. -/
noncomputable abbrev cd (R : Type u) [CommRing R] {N : ℕ} (i : Fin N) :
    ⋀[R]^1 (Fin N → R) →ₗ[R] R := pair 1 fun _ => prj R i

lemma lin_eq_pair (v : ⋀[R]^1 (Fin N → R)) : lin R N v = ∑ i, cd R i v • (X i : Pol R N) := by
  rw [lin_apply]
  simp only [cd, pair_one]
  rfl

/-- The vector `e_i` in `⋀^1 V`. -/
noncomputable def e1 (R : Type u) [CommRing R] {N : ℕ} (i : Fin N) : ⋀[R]^1 (Fin N → R) :=
  exteriorPower.ιMulti R 1 fun _ => Pi.single i 1

lemma lin_e1 (i : Fin N) : lin R N (e1 R i) = X i := by
  rw [lin_apply, e1, exteriorPower.oneEquiv_ιMulti]
  simp [Pi.single_apply]

lemma cd_e1 (i j : Fin N) : cd R i (e1 R j) = if i = j then 1 else 0 := by
  rw [cd, pair_one, e1, exteriorPower.oneEquiv_ιMulti]
  simp [Pi.single_apply]

lemma sum_cd_e1 (v : ⋀[R]^1 (Fin N → R)) : ∑ i, cd R i v • e1 R i = v := by
  apply (exteriorPower.oneEquiv R (Fin N → R)).injective
  rw [map_sum]
  ext j
  simp [pair_one, e1, exteriorPower.oneEquiv_ιMulti, Pi.single_apply]

lemma coe_e1 (i : Fin N) : (e1 R i : EA R N) = ev1 R i := by
  rw [e1, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply]
  simp

/-- An element of `⋀^1 V ⊗ M` in the basis `e_i` of the first factor. -/
lemma tensor_expand {M : Type u} [AddCommGroup M] [Module R M] (t : ⋀[R]^1 (Fin N → R) ⊗[R] M) :
    t = ∑ i, e1 R i ⊗ₜ TensorProduct.lid R M ((cd R i).rTensor M t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
  | tmul v m =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, ← TensorProduct.smul_tmul,
      ← TensorProduct.sum_tmul, sum_cd_e1]

/-- `e_i ⊗ e_j - e_j ⊗ e_i` is in the image of the comultiplication of `⋀²`. -/
lemma exists_comul_one_one (i j : Fin N) :
    ∃ x : ⋀[R]^(1 + 1) (Fin N → R),
      comul R _ 1 1 x = e1 R i ⊗ₜ e1 R j - e1 R j ⊗ₜ e1 R i := by
  have hm : ev1 R i * ev1 R j ∈ ⋀[R]^(1 + 1) (Fin N → R) := by
    rw [← coe_e1, ← coe_e1]
    exact SetLike.mul_mem_graded (e1 R i).2 (e1 R j).2
  refine ⟨⟨_, hm⟩, ?_⟩
  rw [tensor_expand (comul R _ 1 1 _), tensor_expand (e1 R i ⊗ₜ e1 R j - e1 R j ⊗ₜ e1 R i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  apply Subtype.val_injective
  have h1 := comul_one_left (p := 1) k ⟨_, hm⟩
  have h2 : ∀ t : ⋀[R]^1 (Fin N → R) ⊗[R] ⋀[R]^1 (Fin N → R),
      ((TensorProduct.lid R _ ((cd R k).rTensor _ t) : ⋀[R]^1 (Fin N → R)) : EA R N) =
      TensorProduct.lid R (EA R N) (TensorProduct.map (pair 1 fun _ => prj R k)
        (⋀[R]^1 (Fin N → R)).subtype t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
    | tmul v m => simp
  rw [h2, h1]
  simp only [del_ev1_mul]
  rw [map_sub, map_sub, Submodule.coe_sub]
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Submodule.coe_smul, coe_e1, cd_e1]
  have h3 : del R N k (ev1 R j) = if k = j then 1 else 0 := by
    have := del_ev1_mul (R := R) k j 1
    simpa [del_one] using this
  rw [h3]
  split_ifs <;> simp

/-! ### Multiplication of linear forms -/

/-- `v₁ ⊗ … ⊗ vₘ ⊗ z ↦ v₁ ⋯ vₘ • β z`. -/
noncomputable def pre {l : List ℕ} (β : LamN R N l →ₗ[R] Frm R N) :
    (m : ℕ) → (LamN R N (List.replicate m 1 ++ l) →ₗ[R] Frm R N)
  | 0 => β
  | m + 1 => lcons (LinearMap.mk₂ R (fun v z => lin R N v • pre β m z)
      (by intros; rw [map_add, add_smul]) (by intros; rw [map_smul, smul_assoc])
      (by intros; rw [map_add, smul_add]) (by intros; rw [map_smul, smul_comm]))

lemma pre_tcons {l : List ℕ} (β : LamN R N l →ₗ[R] Frm R N) (m : ℕ) (v : ⋀[R]^1 (Fin N → R))
    (z : LamN R N (List.replicate m 1 ++ l)) :
    pre β (m + 1) (tcons v z) = lin R N v • pre β m z := lcons_tcons _ _ _

/-- `e_(w 0) ⊗ … ⊗ e_(w (m-1)) ⊗ u`. -/
noncomputable def word {l : List ℕ} : (m : ℕ) → (Fin m → Fin N) →
    (LamN R N l →ₗ[R] LamN R N (List.replicate m 1 ++ l))
  | 0, _ => LinearMap.id
  | m + 1, w => (tcons (e1 R (w 0)) : LamN R N (List.replicate m 1 ++ l) →ₗ[R]
      LamN R N (1 :: (List.replicate m 1 ++ l))) ∘ₗ word m (Fin.tail w)

lemma word_succ {l : List ℕ} (m : ℕ) (w : Fin (m + 1) → Fin N) (u : LamN R N l) :
    word (m + 1) w u = tcons (e1 R (w 0)) (word m (Fin.tail w) u) := rfl

/-- Two linear maps on `V^{⊗m} ⊗ Lam l` agree if they agree on the words. -/
lemma ext_word {l : List ℕ} {M : Type*} [AddCommGroup M] [Module R M] (m : ℕ)
    {f g : LamN R N (List.replicate m 1 ++ l) →ₗ[R] M}
    (h : ∀ (w : Fin m → Fin N) (u : LamN R N l), f (word m w u) = g (word m w u)) : f = g := by
  induction m with
  | zero => exact LinearMap.ext fun u => h Fin.elim0 u
  | succ m ih =>
    have h1 : ∀ i, f ∘ₗ tcons (e1 R i) = g ∘ₗ tcons (e1 R i) := fun i => ih fun w u => by
      have := h (Fin.cons i w) u
      rwa [word_succ, Fin.cons_zero, Fin.tail_cons] at this
    refine LinearMap.ext fun z => ?_
    induction z using cons_induction with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul v z =>
      rw [← sum_cd_e1 v, map_sum, LinearMap.sum_apply, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, map_smul, map_smul]
      congr 1
      exact congrArg (fun φ => φ z) (h1 i)

lemma pre_word {l : List ℕ} (β : LamN R N l →ₗ[R] Frm R N) (m : ℕ) (w : Fin m → Fin N)
    (u : LamN R N l) : pre β m (word m w u) = (∏ i, (X (w i) : Pol R N)) • β u := by
  induction m with
  | zero => simp [pre, word]
  | succ m ih =>
    rw [word_succ, pre_tcons, ih, lin_e1, smul_smul, Fin.prod_univ_succ]
    rfl

/-- Exchanging two neighbours in a word changes it by a relation. -/
lemma word_swap {l : List ℕ} (m : ℕ) (w : Fin (m + 1) → Fin N) (i : Fin m) (u : LamN R N l) :
    word (m + 1) w u - word (m + 1) (w ∘ Equiv.swap i.castSucc i.succ) u ∈
      Rel R N (List.replicate (m + 1) 1 ++ l) := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    induction i using Fin.cases with
    | zero =>
      have h1 : (w ∘ Equiv.swap (Fin.castSucc 0) (Fin.succ 0)) 0 = w 1 := by simp
      have h2 : Fin.tail (w ∘ Equiv.swap (Fin.castSucc (0 : Fin (m + 1))) (Fin.succ 0)) 0 = w 0 := by
        simp [Fin.tail]
      have h3 : Fin.tail (Fin.tail (w ∘ Equiv.swap (Fin.castSucc (0 : Fin (m + 1)))
          (Fin.succ 0))) = Fin.tail (Fin.tail w) := by
        funext j
        simp only [Fin.tail, Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne]
        · exact Fin.succ_ne_zero _
        · intro h
          have := congrArg Fin.val h
          simp at this
      rw [word_succ, word_succ, word_succ, word_succ, h1, h2, h3]
      obtain ⟨x, hx⟩ := exists_comul_one_one (R := R) (w 0) (w 1)
      have h4 := two_comul_mem_rel x (word m (Fin.tail (Fin.tail w)) u)
      rw [hx, map_sub, two_tmul, two_tmul] at h4
      exact h4
    | succ i =>
      have h1 : (w ∘ Equiv.swap i.succ.castSucc i.succ.succ) 0 = w 0 := by
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne]
        · intro h
          have := congrArg Fin.val h
          simp at this
        · exact (Fin.succ_ne_zero _).symm
      have h2 : Fin.tail (w ∘ Equiv.swap i.succ.castSucc i.succ.succ) =
          Fin.tail w ∘ Equiv.swap i.castSucc i.succ := by
        funext j
        simp only [Fin.tail, Function.comp_apply]
        congr 1
        rw [← Fin.succ_castSucc]
        exact ((Fin.succ_injective _).map_swap _ _ _).symm
      rw [word_succ m.succ w, word_succ m.succ (w ∘ _), h1, h2, ← map_sub]
      exact rel_there _ (ih _ i)

/-- Permuting the letters of a word changes it by a relation. -/
lemma word_perm {l : List ℕ} (m : ℕ) (σ : Equiv.Perm (Fin m)) (w : Fin m → Fin N)
    (u : LamN R N l) :
    word m w u - word m (w ∘ σ) u ∈ Rel R N (List.replicate m 1 ++ l) := by
  cases m with
  | zero =>
    have : w ∘ σ = w := funext fun i => i.elim0
    rw [this, sub_self]
    exact Submodule.zero_mem _
  | succ m =>
    have hσ : σ ∈ Submonoid.closure
        (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    induction hσ using Submonoid.closure_induction generalizing w with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact word_swap m w i u
    | one =>
      have : w ∘ (1 : Equiv.Perm (Fin (m + 1))) = w := rfl
      rw [this, sub_self]
      exact Submodule.zero_mem _
    | mul x y _ _ hx hy =>
      have h := Submodule.add_mem _ (hx w) (hy (w ∘ x))
      rw [sub_add_sub_cancel] at h
      exact h

/-- Two words with the same content differ by a permutation. -/
lemma exists_perm {m : ℕ} (w w' : Fin m → Fin N)
    (h : ∑ i, Finsupp.single (w i) 1 = ∑ i, Finsupp.single (w' i) 1) :
    ∃ σ : Equiv.Perm (Fin m), w' ∘ σ = w := by
  have h1 : ∀ (v : Fin m → Fin N) (c : Fin N), (∑ i, Finsupp.single (v i) 1 : Fin N →₀ ℕ) c =
      Fintype.card {i // v i = c} := by
    intro v c
    rw [sum_apply, Fintype.card_subtype, Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by simp [Finsupp.single_apply, eq_comm]
  have h2 : ∀ c, Fintype.card {i // w i = c} = Fintype.card {i // w' i = c} := fun c => by
    rw [← h1, ← h1, h]
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (h2 c),
    funext fun i => Equiv.ofFiberEquiv_map _ i⟩

/-- Every monomial of degree `m` is the content of a word of length `m`. -/
lemma exists_word (m : ℕ) (μ : Fin N →₀ ℕ) (h : μ.degree = m) :
    ∃ w : Fin m → Fin N, ∑ i, Finsupp.single (w i) 1 = μ := by
  induction m generalizing μ with
  | zero => exact ⟨Fin.elim0, by simpa using ((Finsupp.degree_eq_zero_iff μ).mp h).symm⟩
  | succ m ih =>
    obtain ⟨j, hj⟩ : ∃ j, μ j ≠ 0 := by
      by_contra hc
      push Not at hc
      have : μ = 0 := Finsupp.ext hc
      rw [this] at h
      simp at h
    have h1 : μ - Finsupp.single j 1 + Finsupp.single j 1 = μ := by
      refine tsub_add_cancel_of_le ?_
      rw [Finsupp.single_le_iff]
      omega
    have h2 := congrArg Finsupp.degree h1
    rw [map_add, Finsupp.degree_single] at h2
    obtain ⟨w, hw⟩ := ih (μ - Finsupp.single j 1) (by omega)
    refine ⟨Fin.cons j w, ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [hw, add_comm, h1]

lemma prod_X_eq {m : ℕ} (w : Fin m → Fin N) :
    ∏ i, (X (w i) : Pol R N) = monomial (∑ i, Finsupp.single (w i) 1) 1 := by
  rw [monomial_sum_one]
  rfl

end ThimblesProj
