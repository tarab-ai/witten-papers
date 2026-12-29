-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProj.Words

/-!
# The finest terms and their images

`Base l h` identifies `Lam l` with `⋀^h V`, for `l = []`, `h = 0` and for `l = [h]`.  Then

* `ev B m : V^{⊗m} ⊗ Lam l → S_m ⊗ ⋀^h`, `v₁ ⊗ … ⊗ vₘ ⊗ x ↦ v₁ ⋯ vₘ ⊗ x`: onto (`ev_surj`), with
  kernel in the splitting relations (`ev_ker`);
* `lev b B m : ⋀^b ⊗ V^{⊗m} ⊗ Lam l → Hom(⋀^(N-b), S_m ⊗ ⋀^h)`,
  `y ⊗ z ↦ (α ↦ vol (α ∧ y) • ev z)`: the same (`lev_surj`, `lev_ker`);
* `ev_cut_right`, `lev_cut_left`, `lev_cut_right`, `lev_two`: the splittings of the blocks at the
  ends correspond to the two Euler contractions and to `cop`.
-/

universe u

open MvPolynomial Thimbles
open scoped TensorProduct

namespace ThimblesProj

variable {R : Type u} [CommRing R] {N : ℕ}

/-- An identification of `Lam l` with `⋀^h V`. -/
structure Base (R : Type u) [CommRing R] (N : ℕ) (l : List ℕ) (h : ℕ) where
  /-- the embedding of `Lam l` in the exterior algebra -/
  β : LamN R N l →ₗ[R] EA R N
  /-- a left inverse -/
  ρ : EA R N →ₗ[R] LamN R N l
  left_inv : ∀ u, ρ (β u) = u
  mem : ∀ u, β u ∈ ⋀[R]^h (Fin N → R)
  surj : ∀ J : Finset (Fin N), J.card = h → β (ρ (eb R N J)) = eb R N J

/-- `Lam [] = R`. -/
noncomputable def nilE (R : Type u) [CommRing R] (N : ℕ) : LamN R N [] ≃ₗ[R] R :=
  LinearEquiv.refl R R

/-- `Lam [] = R = ⋀^0 V`. -/
noncomputable def Base.nil (R : Type u) [CommRing R] (N : ℕ) : Base R N [] 0 where
  β := (Algebra.linearMap R (EA R N)) ∘ₗ (nilE R N).toLinearMap
  ρ := (nilE R N).symm.toLinearMap ∘ₗ (eb R N).coord ∅
  left_inv u := by
    apply (nilE R N).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      Module.Basis.coord_apply, Algebra.linearMap_apply]
    rw [Algebra.algebraMap_eq_smul_one, ← eb_empty, map_smul, Module.Basis.repr_self, smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  mem u := SetLike.algebraMap_mem_graded (fun i : ℕ => ⋀[R]^i (Fin N → R)) (nilE R N u)
  surj J hJ := by
    obtain rfl := Finset.card_eq_zero.mp hJ
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      Module.Basis.coord_apply, Algebra.linearMap_apply]
    rw [Module.Basis.repr_self, Finsupp.single_eq_same, map_one, eb_empty]

/-- `Lam [h] = ⋀^h V ⊗ R = ⋀^h V`. -/
noncomputable def Base.single (R : Type u) [CommRing R] (N h : ℕ) : Base R N [h] h where
  β := lcons (LinearMap.mk₂ R
    (fun (x : ⋀[R]^h (Fin N → R)) (u : LamN R N []) => nilE R N u • (x : EA R N))
    (fun x y u => by rw [Submodule.coe_add, smul_add])
    (fun c x u => by rw [Submodule.coe_smul, smul_comm])
    (fun x u v => by rw [map_add, add_smul])
    (fun c x u => by rw [map_smul, smul_assoc]))
  ρ := (tcons (l := [])).flip ((nilE R N).symm 1) ∘ₗ
    ExteriorAlgebra.toExteriorPower R (Fin N → R) h
  left_inv u := by
    induction u using cons_induction with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul v u =>
      rw [lcons_tcons, LinearMap.mk₂_apply, LinearMap.comp_apply, map_smul,
        ExteriorAlgebra.toExteriorPower_coe, map_smul, LinearMap.flip_apply, ← map_smul, ← map_smul,
        smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  mem u := by
    induction u using cons_induction with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul v r =>
      rw [lcons_tcons]
      exact Submodule.smul_mem _ _ v.2
  surj J hJ := by
    subst hJ
    have h1 := ExteriorAlgebra.toExteriorPower_coe (R := R) (M := Fin N → R) _ ⟨_, eb_mem (R := R) J⟩
    change ExteriorAlgebra.toExteriorPower R (Fin N → R) _ (eb R N J) = _ at h1
    rw [LinearMap.comp_apply, h1, LinearMap.flip_apply, lcons_tcons, LinearMap.mk₂_apply,
      LinearEquiv.apply_symm_apply, one_smul]

lemma nil_β (u : LamN R N []) : (Base.nil R N).β u = algebraMap R (EA R N) (nilE R N u) := rfl

lemma single_β (h : ℕ) (x : ⋀[R]^h (Fin N → R)) (u : LamN R N []) :
    (Base.single R N h).β (tcons x u) = nilE R N u • (x : EA R N) := lcons_tcons _ _ _

variable {l : List ℕ} {h : ℕ}

/-- `v₁ ⊗ … ⊗ vₘ ⊗ x ↦ v₁ ⋯ vₘ ⊗ x`. -/
noncomputable def ev (B : Base R N l h) (m : ℕ) :
    LamN R N (List.replicate m 1 ++ l) →ₗ[R] Frm R N := pre (inc R N ∘ₗ B.β) m

/-- Forms in `S_m ⊗ ⋀^h`. -/
structure Hg (h : ℤ) (m : ℕ) (κ : Frm R N) : Prop where
  hom : ∀ J, ((fb R N).repr κ J).IsHomogeneous m
  tgt : ∀ J : Finset (Fin N), (J.card : ℤ) ≠ h → (fb R N).repr κ J = 0

lemma Typ.hg {p q : ℤ} {m : ℕ} {Y : FEnd R N} (h : Typ p q m Y) (I : Finset (Fin N)) :
    Hg q m (Y (fb R N I)) := ⟨h.hom I, h.tgt I⟩

lemma Hg.add {h : ℤ} {m : ℕ} {κ κ' : Frm R N} (h1 : Hg h m κ) (h2 : Hg h m κ') :
    Hg h m (κ + κ') :=
  ⟨fun J => by rw [map_add, add_apply]; exact (h1.hom J).add (h2.hom J),
    fun J hJ => by rw [map_add, add_apply, h1.tgt J hJ, h2.tgt J hJ, add_zero]⟩

/-- **`ev` is onto `S_m ⊗ ⋀^h`.** -/
theorem ev_surj (B : Base R N l h) {m : ℕ} {κ : Frm R N} (hκ : Hg h m κ) : ∃ z, ev B m z = κ := by
  change κ ∈ LinearMap.range (ev B m)
  rw [← (fb R N).sum_repr κ]
  refine Submodule.sum_mem _ fun J _ => ?_
  by_cases hJ : J.card = h
  · set f := (fb R N).repr κ J with hf
    rw [f.as_sum, Finset.sum_smul]
    refine Submodule.sum_mem _ fun μ hμ => ?_
    have h1 : μ.degree = m := by
      have := hκ.hom J (mem_support_iff.mp hμ)
      rwa [Finsupp.degree_eq_weight_one]
    obtain ⟨w, hw⟩ := exists_word m μ h1
    refine ⟨f.coeff μ • word m w (B.ρ (eb R N J)), ?_⟩
    rw [map_smul, ev, pre_word, LinearMap.comp_apply, B.surj J hJ, prod_X_eq, hw, ← smul_assoc,
      smul_monomial, smul_eq_mul, mul_one, fb_apply]
    rfl
  · rw [hκ.tgt J (by exact_mod_cast hJ), zero_smul]
    exact Submodule.zero_mem _

/-- The inverse of `ev` modulo the splitting relations: `x^μ ⊗ a` goes to the class of
`e_(w 0) ⊗ … ⊗ e_(w (m-1)) ⊗ a` for any word `w` with content `μ`. -/
noncomputable def sec (B : Base R N l h) (m : ℕ) :
    Frm R N →ₗ[R] LamN R N (List.replicate m 1 ++ l) ⧸ Rel R N (List.replicate m 1 ++ l) :=
  TensorProduct.lift ((basisMonomials (Fin N) R).constr R fun μ =>
    if hμ : μ.degree = m then
      ((Rel R N (List.replicate m 1 ++ l)).mkQ ∘ₗ word m (exists_word m μ hμ).choose) ∘ₗ B.ρ
    else 0)

lemma sec_ev (B : Base R N l h) (m : ℕ) (z : LamN R N (List.replicate m 1 ++ l)) :
    sec B m (ev B m z) = (Rel R N (List.replicate m 1 ++ l)).mkQ z := by
  have h1 : sec B m ∘ₗ ev B m = (Rel R N (List.replicate m 1 ++ l)).mkQ := by
    refine ext_word m fun w u => ?_
    rw [LinearMap.comp_apply, ev, pre_word, prod_X_eq, LinearMap.comp_apply, inc_apply,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one, sec, TensorProduct.lift.tmul]
    have h2 := (basisMonomials (Fin N) R).constr_basis R (fun μ =>
      if hμ : μ.degree = m then
        ((Rel R N (List.replicate m 1 ++ l)).mkQ ∘ₗ word m (exists_word m μ hμ).choose) ∘ₗ B.ρ
      else 0) (∑ i, Finsupp.single (w i) 1)
    have hd : (∑ i, Finsupp.single (w i) 1 : Fin N →₀ ℕ).degree = m := by simp
    rw [coe_basisMonomials, dite_eq_left hd] at h2
    refine (congrArg (fun φ => φ (B.β u)) h2).trans ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, B.left_inv, Submodule.mkQ_apply,
      Submodule.mkQ_apply, Submodule.Quotient.eq]
    obtain ⟨σ, hσ⟩ := exists_perm _ _ (exists_word m _ hd).choose_spec
    rw [← hσ, ← neg_sub]
    exact Submodule.neg_mem _ (word_perm m σ w u)
  exact congrArg (fun φ => φ z) h1

/-- **The kernel of `ev` consists of splitting relations.** -/
theorem ev_ker (B : Base R N l h) {m : ℕ} {z : LamN R N (List.replicate m 1 ++ l)}
    (hz : ev B m z = 0) : z ∈ Rel R N (List.replicate m 1 ++ l) := by
  rw [← Submodule.ker_mkQ (Rel R N (List.replicate m 1 ++ l)), LinearMap.mem_ker, ← sec_ev B, hz,
    map_zero]

/-! ### A block on the left -/

/-- `y ⊗ z ↦ (α ↦ vol (α ∧ y) • ev z)`. -/
noncomputable def lev (b : ℕ) (B : Base R N l h) (m : ℕ) :
    LamN R N (b :: (List.replicate m 1 ++ l)) →ₗ[R] FEnd R N :=
  lcons (LinearMap.mk₂ R (fun (y : ⋀[R]^b (Fin N → R)) z => actT R N ((y : EA R N) ⊗ₜ ev B m z))
    (by intros; simp [TensorProduct.add_tmul])
    (by intros; rw [Submodule.coe_smul, ← TensorProduct.smul_tmul', map_smul])
    (by intros; simp [TensorProduct.tmul_add]) (by intros; simp))

lemma lev_tcons {b : ℕ} (B : Base R N l h) (m : ℕ) (y : ⋀[R]^b (Fin N → R))
    (z : LamN R N (List.replicate m 1 ++ l)) :
    lev b B m (tcons y z) = actT R N ((y : EA R N) ⊗ₜ ev B m z) := lcons_tcons _ _ _

lemma lev_tcons_apply {b : ℕ} (B : Base R N l h) (m : ℕ) (y : ⋀[R]^b (Fin N → R))
    (z : LamN R N (List.replicate m 1 ++ l)) (α : Frm R N) :
    lev b B m (tcons y z) α = act R N y α • ev B m z := by rw [lev_tcons, actT_tmul]

private lemma lev_ker_aux {b : ℕ} {l' : List ℕ} (E : LamN R N l' →ₗ[R] Frm R N)
    (s : Frm R N →ₗ[R] LamN R N l' ⧸ Rel R N l') (hs : s ∘ₗ E = (Rel R N l').mkQ)
    (F : LamN R N (b :: l') →ₗ[R] FEnd R N)
    (hF : ∀ (y : ⋀[R]^b (Fin N → R)) u, F (tcons y u) = actT R N ((y : EA R N) ⊗ₜ E u))
    (z : LamN R N (b :: l')) (hz : F z = 0) : z ∈ Rel R N (b :: l') := by
  let F' : ⋀[R]^b (Fin N → R) ⊗[R] LamN R N l' →ₗ[R] FEnd R N := F
  have h2 : ∀ x : ⋀[R]^b (Fin N → R) ⊗[R] LamN R N l',
      actT R N ((⋀[R]^b (Fin N → R)).subtype.rTensor _ (E.lTensor _ x)) = F' x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]
    | tmul y u => exact (hF y u).symm
  let θ : ⋀[R]^b (Fin N → R) ⊗[R] (LamN R N l' ⧸ Rel R N l') →ₗ[R]
      LamN R N (b :: l') ⧸ Rel R N (b :: l') :=
    TensorProduct.lift (LinearMap.mk₂ R
      (fun v u => (Rel R N l').mapQ (Rel R N (b :: l')) (tcons v) (fun u hu => rel_there v hu) u)
      (fun v v' u => by
        induction u using Submodule.Quotient.induction_on with
        | H u => simp [Submodule.mapQ_apply])
      (fun c v u => by
        induction u using Submodule.Quotient.induction_on with
        | H u => simp [Submodule.mapQ_apply])
      (fun v u u' => by rw [map_add]) (fun c v u => by rw [map_smul]))
  have h5 : ∀ x : ⋀[R]^b (Fin N → R) ⊗[R] LamN R N l',
      θ ((Rel R N l').mkQ.lTensor _ x) = (Rel R N (b :: l')).mkQ x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy]
      exact (map_add (Rel R N (b :: l')).mkQ _ _).symm
    | tmul y u => rfl
  have key : ∀ x : ⋀[R]^b (Fin N → R) ⊗[R] LamN R N l', F' x = 0 →
      (Rel R N (b :: l')).mkQ x = 0 := by
    intro x hx
    have h1 : E.lTensor (⋀[R]^b (Fin N → R)) x = 0 := actT_injective _ ((h2 x).trans hx)
    rw [← h5, ← hs, LinearMap.lTensor_comp, LinearMap.comp_apply, h1, map_zero, map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mp (key z hz)

/-- **The kernel of `lev` consists of splitting relations.** -/
theorem lev_ker {b : ℕ} (B : Base R N l h) {m : ℕ}
    {z : LamN R N (b :: (List.replicate m 1 ++ l))} (hz : lev b B m z = 0) :
    z ∈ Rel R N (b :: (List.replicate m 1 ++ l)) :=
  lev_ker_aux (ev B m) (sec B m) (LinearMap.ext fun u => sec_ev B m u) (lev b B m)
    (lev_tcons B m) z hz

/-- **`lev` reaches every map of type `(N - b, h, m)`.** -/
theorem lev_surj {b : ℕ} (B : Base R N l h) {m : ℕ} {p : ℤ} (hp : p + b = N) {Y : FEnd R N}
    (hY : Typ p h m Y) : ∃ z, lev b B m z = Y := by
  change Y ∈ LinearMap.range (lev b B m)
  rw [← actT_surjective Y, map_sum]
  refine Submodule.sum_mem _ fun K _ => ?_
  by_cases hK : K.card = b
  · subst hK
    obtain ⟨z, hz⟩ := ev_surj B (hY.hg Kᶜ)
    refine ⟨tcons ⟨eb R N K, eb_mem K⟩ (((sgn Kᶜ : ℤ) : R) • z), ?_⟩
    rw [lev_tcons, map_smul, hz]
  · have h1 : Y (fb R N Kᶜ) = 0 := by
      refine (fb R N).repr.injective (Finsupp.ext fun J => ?_)
      rw [map_zero]
      refine hY.src _ _ ?_
      have : K.card ≤ N := by simpa using Finset.card_le_univ K
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    rw [h1, smul_zero, TensorProduct.tmul_zero, map_zero]
    exact Submodule.zero_mem _

/-! ### Splitting the blocks at the ends -/

lemma ev_tcons (B : Base R N l h) (m : ℕ) (v : ⋀[R]^1 (Fin N → R))
    (z : LamN R N (List.replicate m 1 ++ l)) :
    ev B (m + 1) (tcons v z) = lin R N v • ev B m z := pre_tcons _ _ _ _

lemma ev_zero (B : Base R N l h) (z : LamN R N l) : ev B 0 z = inc R N (B.β z) := rfl

/-- The splitting `⋀^(1+n) → V ⊗ ⋀^n` gives the contraction with the Euler field. -/
lemma ev_two (n : ℕ) (x : ⋀[R]^(1 + n) (Fin N → R)) (u : LamN R N []) :
    ev (Base.single R N n) 1 (two u (comul R _ 1 n x)) =
      nilE R N u • euler R N (inc R N x) := by
  have h1 : ∀ t : ⋀[R]^1 (Fin N → R) ⊗[R] ⋀[R]^n (Fin N → R),
      ev (Base.single R N n) 1 (two u t) = nilE R N u • ∑ i, (X i : Pol R N) •
        inc R N (TensorProduct.lid R (EA R N) (TensorProduct.map (pair 1 fun _ => prj R i)
          (⋀[R]^n (Fin N → R)).subtype t)) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]
    | tmul v y =>
      rw [two_tmul]
      refine (ev_tcons (Base.single R N n) 0 v (tcons y u)).trans ?_
      rw [ev_zero, single_β, lin_eq_pair, Finset.sum_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.map_tmul, TensorProduct.lid_tmul, map_smul, map_smul, smul_assoc,
        smul_comm (X i : Pol R N) (cd R i v), smul_comm (nilE R N u) (cd R i v),
        smul_comm (nilE R N u) (X i : Pol R N)]
      rfl
  rw [h1, euler_inc]
  simp only [comul_one_left]

/-- Splitting the last block: every Euler contraction of an element `ev z` comes from a
splitting relation. -/
theorem ev_cut_right (n m : ℕ) (z : LamN R N (List.replicate m 1 ++ [1 + n])) :
    ∃ z' ∈ Rel R N (List.replicate (m + 1) 1 ++ [n]),
      ev (Base.single R N n) (m + 1) z' = euler R N (ev (Base.single R N (1 + n)) m z) := by
  induction m with
  | zero =>
    change LamN R N ((1 + n) :: []) at z
    induction z using cons_induction with
    | add x y hx hy =>
      obtain ⟨x', h1, h2⟩ := hx
      obtain ⟨y', h3, h4⟩ := hy
      exact ⟨x' + y', Submodule.add_mem _ h1 h3, by rw [map_add, h2, h4, ← map_add, ← map_add]⟩
    | tmul x u =>
      refine ⟨two u (comul R _ 1 n x), two_comul_mem_rel x u, ?_⟩
      rw [ev_two, ev_zero, single_β, map_smul, LinearMap.map_smul_of_tower]
  | succ m ih =>
    change LamN R N (1 :: (List.replicate m 1 ++ [1 + n])) at z
    induction z using cons_induction with
    | add x y hx hy =>
      obtain ⟨x', h1, h2⟩ := hx
      obtain ⟨y', h3, h4⟩ := hy
      exact ⟨x' + y', Submodule.add_mem _ h1 h3, by rw [map_add, h2, h4, ← map_add, ← map_add]⟩
    | tmul v z =>
      obtain ⟨z', h1, h2⟩ := ih z
      exact ⟨tcons v z', rel_there v h1, by
        rw [ev_tcons, h2, ← map_smul]
        exact congrArg (euler R N) (ev_tcons _ m v z).symm⟩

/-- The same with a block on the left. -/
theorem lev_cut_right (b n m : ℕ) (z : LamN R N (b :: (List.replicate m 1 ++ [1 + n]))) :
    ∃ z' ∈ Rel R N (b :: (List.replicate (m + 1) 1 ++ [n])),
      lev b (Base.single R N n) (m + 1) z' =
        euler R N ∘ₗ lev b (Base.single R N (1 + n)) m z := by
  induction z using cons_induction with
  | add x y hx hy =>
    obtain ⟨x', h1, h2⟩ := hx
    obtain ⟨y', h3, h4⟩ := hy
    exact ⟨x' + y', Submodule.add_mem _ h1 h3, by
      rw [map_add, h2, h4, map_add, LinearMap.comp_add]⟩
  | tmul y z =>
    obtain ⟨z', h1, h2⟩ := ev_cut_right n m z
    refine ⟨tcons y z', rel_there y h1, LinearMap.ext fun α => ?_⟩
    rw [lev_tcons_apply, h2, LinearMap.comp_apply, lev_tcons_apply, map_smul]

/-- The splitting `⋀^(b+1) → ⋀^b ⊗ V` of the first block gives the contraction with the Euler field
before the map. -/
theorem lev_two_one (B : Base R N l h) (b m : ℕ) (y : ⋀[R]^(b + 1) (Fin N → R))
    (z : LamN R N (List.replicate m 1 ++ l)) :
    lev b B (m + 1) (by exact two z (comul R _ b 1 y)) =
      ((-1) ^ (N + 1) : R) • (lev (b + 1) B m (tcons y z) ∘ₗ euler R N) := by
  have h1 : ∀ t : ⋀[R]^b (Fin N → R) ⊗[R] ⋀[R]^1 (Fin N → R),
      lev b B (m + 1) (by exact two z t) = ∑ i, (X i : Pol R N) • actT R N
        (TensorProduct.rid R (EA R N) (TensorProduct.map (⋀[R]^b (Fin N → R)).subtype
          (pair 1 fun _ => prj R i) t) ⊗ₜ ev B m z) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib, TensorProduct.add_tmul]
    | tmul y v =>
      refine LinearMap.ext fun α => ?_
      rw [two_tmul]
      refine (lev_tcons_apply B (m + 1) y (tcons v z) α).trans ?_
      rw [ev_tcons, lin_eq_pair, Finset.sum_smul, Finset.smul_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.smul_apply, actT_tmul, TensorProduct.map_tmul, TensorProduct.rid_tmul,
        map_smul, LinearMap.smul_apply, smul_assoc, smul_assoc, smul_comm (X i : Pol R N) (cd R i v),
        smul_comm (act R N y α) (cd R i v), smul_comm (act R N y α) (X i : Pol R N)]
      rfl
  rw [h1]
  refine LinearMap.ext fun α => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, lev_tcons_apply, act_euler, smul_assoc,
    smul_smul, ← pow_add, LinearMap.sum_apply, Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comul_one_right, LinearMap.smul_apply, actT_tmul, map_smul, LinearMap.smul_apply,
    smul_assoc, smul_comm (X i : Pol R N), smul_smul]
  congr 1
  rw [show N + 1 + (N + b + 1) = b + 2 * (N + 1) by ring, pow_add, pow_mul]
  simp

/-- Splitting the first block, `⋀^(b+1) → ⋀^b ⊗ V`. -/
theorem lev_cut_left (B : Base R N l h) (b m : ℕ)
    (z : LamN R N ((b + 1) :: (List.replicate m 1 ++ l))) :
    ∃ z' ∈ Rel R N (b :: (List.replicate (m + 1) 1 ++ l)),
      lev b B (m + 1) z' = lev (b + 1) B m z ∘ₗ euler R N := by
  induction z using cons_induction with
  | add x y hx hy =>
    obtain ⟨x', h1, h2⟩ := hx
    obtain ⟨y', h3, h4⟩ := hy
    exact ⟨x' + y', Submodule.add_mem _ h1 h3, by
      rw [map_add, h2, h4, map_add, LinearMap.add_comp]⟩
  | tmul y z =>
    refine ⟨((-1) ^ (N + 1) : R) • two z (comul R _ b 1 y),
      Submodule.smul_mem _ _ (two_comul_mem_rel y z), ?_⟩
    rw [map_smul]
    refine (congrArg (fun φ => ((-1) ^ (N + 1) : R) • φ) (lev_two_one B b m y z)).trans ?_
    rw [smul_smul, ← pow_add, ← two_mul, pow_mul]
    simp

/-- Splitting `⋀^(b+n) → ⋀^b ⊗ ⋀^n`. -/
theorem lev_two (b n : ℕ) (x : ⋀[R]^(b + n) (Fin N → R)) (u : LamN R N []) :
    lev b (Base.single R N n) 0 (two u (comul R _ b n x)) = nilE R N u • cop b n x := by
  rw [cop]
  generalize comul R (Fin N → R) b n x = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy, smul_add]
  | tmul y y' =>
    rw [two_tmul]
    refine (lev_tcons (Base.single R N n) 0 y (tcons y' _)).trans ?_
    rw [ev_zero, single_β, map_smul, TensorProduct.tmul_smul, map_smul]
    rfl

theorem lev_cut_two (b n : ℕ) (x : ⋀[R]^(b + n) (Fin N → R)) :
    ∃ z' ∈ Rel R N (b :: (List.replicate 0 1 ++ [n])),
      lev b (Base.single R N n) 0 z' = cop b n x := by
  refine ⟨two ((nilE R N).symm 1) (comul R _ b n x), two_comul_mem_rel x _, ?_⟩
  exact (lev_two b n x _).trans (by rw [LinearEquiv.apply_symm_apply, one_smul])

end ThimblesProj
