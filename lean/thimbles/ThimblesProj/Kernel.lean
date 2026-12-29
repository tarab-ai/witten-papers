-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProj.GradedHom

/-!
# The splitting relations are exactly the kernels

Four statements, one for each kind of source (`S(j)` or `Ω^p(p+k)`) and of target.  In each of them
the kernel of the map from the finest term to the homomorphisms is the submodule `Rel` of the
splitting relations.
-/

universe u

open MvPolynomial Thimbles
open scoped TensorProduct

namespace ThimblesProj

variable {R : Type u} [CommRing R] {N : ℕ} {l : List ℕ} {h : ℕ}

/-! ### The relations go to zero -/

lemma euler_inc_one (v : ⋀[R]^1 (Fin N → R)) : euler R N (inc R N v) = lin R N v • fb R N ∅ := by
  rw [← sum_cd_e1 v]
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, lin_e1, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul_of_tower, smul_assoc, euler_inc, Finset.sum_eq_single i]
  · have h3 : del R N i (e1 R i) = 1 := by
      have := del_ev1_mul (R := R) i i 1
      rw [coe_e1]
      simpa [del_one] using this
    rw [h3, inc_apply, fb_apply, eb_empty]
  · intro j _ hj
    have h3 : del R N j (e1 R i) = 0 := by
      have := del_ev1_mul (R := R) j i 1
      rw [coe_e1]
      simpa [del_one, hj] using this
    rw [h3, map_zero, smul_zero]
  · simp

/-- `V ⊗ V`: multiplication is commutative. -/
lemma ev_two_one_one (B : Base R N l h) (m : ℕ) (x : ⋀[R]^(1 + 1) (Fin N → R))
    (z : LamN R N (List.replicate m 1 ++ l)) : 
    ev B (m + 1 + 1) (by exact two z (comul R _ 1 1 x)) = 0 := by
  have h1 : ∀ t : ⋀[R]^1 (Fin N → R) ⊗[R] ⋀[R]^1 (Fin N → R),
      ev B (m + 1 + 1) (by exact two z t) = proj0 R N (euler R N
        (ev (Base.single R N 1) 1 (two ((nilE R N).symm 1) t))) • ev B m z := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy, add_smul]
    | tmul v v' =>
      rw [two_tmul, two_tmul]
      have h2 : ev (Base.single R N 1) 1 (tcons v (tcons v' ((nilE R N).symm 1))) =
          lin R N v • inc R N v' := by
        refine (ev_tcons (Base.single R N 1) 0 v (tcons v' ((nilE R N).symm 1))).trans ?_
        rw [ev_zero, single_β, LinearEquiv.apply_symm_apply, one_smul]
      have h3 : ev B (m + 1 + 1) (by exact tcons v (tcons v' z)) = lin R N v • lin R N v' • ev B m z := by
        refine (ev_tcons B (m + 1) v (tcons v' z)).trans ?_
        rw [ev_tcons]
      refine h3.trans ?_
      rw [h2, map_smul, euler_inc_one, map_smul, map_smul, proj0, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, mul_smul]
  rw [h1, ev_two, LinearMap.map_smul_of_tower, euler_euler, smul_zero, map_zero, zero_smul]

private lemma ev_rel_aux (B : Base R N l h) (F : FEnd R N)
    (h0 : ∀ l' (c : Cut l' l) z, F (ev B 0 (c.map R (Fin N → R) z)) = 0)
    (h1 : ∀ l' (c : Cut l' (1 :: l)) z, F (ev B 1 (c.map R (Fin N → R) z)) = 0) :
    ∀ (m : ℕ) l' (c : Cut l' (List.replicate m 1 ++ l)) z,
      F (ev B m (c.map R (Fin N → R) z)) = 0
  | 0 => h0
  | 1 => h1
  | m + 2 => by
    intro l' c z
    change Cut l' (1 :: 1 :: (List.replicate m 1 ++ l)) at c
    cases c with
    | here a b s =>
      induction z using cons_induction with
      | add x y hx hy =>
        rw [map_add]
        refine (congrArg F (map_add (ev B (m + 2)) _ _)).trans ?_
        rw [map_add]
        exact (congrArg₂ (· + ·) hx hy).trans (add_zero _)
      | tmul x z =>
        rw [map_here]
        exact (congrArg F (ev_two_one_one B m x z)).trans (map_zero F)
    | there _ c =>
      induction z using cons_induction with
      | add x y hx hy =>
        rw [map_add]
        refine (congrArg F (map_add (ev B (m + 2)) _ _)).trans ?_
        rw [map_add]
        exact (congrArg₂ (· + ·) hx hy).trans (add_zero _)
      | tmul v z =>
        rw [map_there]
        refine (congrArg F (ev_tcons B (m + 1) v _)).trans ?_
        rw [map_smul, ev_rel_aux B F h0 h1 (m + 1) _ c z, smul_zero]

/-- Relations go to zero, lower target. -/
theorem ev_nil_rel {m : ℕ} {z : LamN R N (List.replicate m 1 ++ [])}
    (hz : z ∈ Rel R N (List.replicate m 1 ++ [])) : ev (Base.nil R N) m z = 0 := by
  have h1 : Rel R N (List.replicate m 1 ++ []) ≤ LinearMap.ker (ev (Base.nil R N) m) := by
    refine rel_le fun l' c z => ?_
    rw [LinearMap.mem_ker]
    refine ev_rel_aux (Base.nil R N) LinearMap.id (fun l' c => ?_) (fun l' c => ?_) m l' c z
    · cases c
    · cases c with
      | there _ c => cases c
  exact h1 hz

/-- Relations go to zero, upper target. -/
theorem ev_single_rel {n m : ℕ} {z : LamN R N (List.replicate m 1 ++ [n])}
    (hz : z ∈ Rel R N (List.replicate m 1 ++ [n])) :
    euler R N (ev (Base.single R N n) m z) = 0 := by
  have h1 : Rel R N (List.replicate m 1 ++ [n]) ≤
      LinearMap.ker ((euler R N).restrictScalars R ∘ₗ ev (Base.single R N n) m) := by
    refine rel_le fun l' c z => ?_
    rw [LinearMap.mem_ker]
    refine ev_rel_aux (Base.single R N n) (euler R N) (fun l' c => ?_) (fun l' c => ?_) m l' c z
    · cases c with
      | there _ c => cases c
    · intro z
      cases c with
      | here a b s =>
        induction z using cons_induction with
        | add x y hx hy =>
          rw [map_add, map_add, map_add, hx, hy, add_zero]
        | tmul x u =>
          rw [map_here]
          refine (congrArg (euler R N) (ev_two n x u)).trans ?_
          rw [LinearMap.map_smul_of_tower, euler_euler, smul_zero]
      | there _ c =>
        cases c with
        | there _ c => cases c
  exact h1 hz

/-- The target contraction may be moved inside. -/
lemma lev_comp {b : ℕ} (B : Base R N l h) (m : ℕ) (F : FEnd R N) (y : ⋀[R]^b (Fin N → R))
    (z : LamN R N (List.replicate m 1 ++ l)) :
    F ∘ₗ lev b B m (tcons y z) = actT R N ((y : EA R N) ⊗ₜ F (ev B m z)) := by
  refine LinearMap.ext fun α => ?_
  rw [LinearMap.comp_apply, lev_tcons_apply, map_smul, actT_tmul]

private lemma lev_there {b : ℕ} (B : Base R N l h) (m : ℕ) (F : FEnd R N)
    (h1 : ∀ z ∈ Rel R N (List.replicate m 1 ++ l), F (ev B m z) = 0) {l' : List ℕ}
    (c : Cut l' (List.replicate m 1 ++ l)) (z : LamN R N (b :: l')) :
    F ∘ₗ lev b B m ((Cut.there b c).map R (Fin N → R) z) ∘ₗ euler R N = 0 := by
  induction z using cons_induction with
  | add x y hx hy =>
    rw [map_add, map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy, add_zero]
  | tmul y z =>
    rw [map_there, ← LinearMap.comp_assoc, lev_comp, h1 _ (cut_mem_rel _ _), TensorProduct.tmul_zero,
      map_zero, LinearMap.zero_comp]

private lemma lev_here {b : ℕ} (B : Base R N l h) (m : ℕ) (F : FEnd R N)
    (z : LamN R N ((b + 1) :: (List.replicate m 1 ++ l))) :
    F ∘ₗ lev b B (m + 1) (by exact (Cut.here b 1 (List.replicate m 1 ++ l)).map R (Fin N → R) z) ∘ₗ
      euler R N = 0 := by
  induction z using cons_induction with
  | add x y hx hy =>
    rw [map_add]
    refine (congrArg (fun φ => F ∘ₗ φ ∘ₗ euler R N) (map_add (lev b B (m + 1)) _ _)).trans ?_
    rw [LinearMap.add_comp, LinearMap.comp_add]
    exact (congrArg₂ (· + ·) hx hy).trans (add_zero _)
  | tmul y z =>
    rw [map_here]
    refine (congrArg (fun φ => F ∘ₗ φ ∘ₗ euler R N) (lev_two_one B b m y z)).trans ?_
    rw [LinearMap.smul_comp, LinearMap.comp_assoc, euler_comp_euler, LinearMap.comp_zero, smul_zero,
      LinearMap.comp_zero]

/-- Relations go to zero, upper source and lower target. -/
theorem lev_nil_rel {b m : ℕ} {z : LamN R N (b :: (List.replicate m 1 ++ []))}
    (hz : z ∈ Rel R N (b :: (List.replicate m 1 ++ []))) :
    lev b (Base.nil R N) m z ∘ₗ euler R N = 0 := by
  let P : Submodule R (LamN R N (b :: (List.replicate m 1 ++ []))) :=
    { carrier := {z | lev b (Base.nil R N) m z ∘ₗ euler R N = 0}
      add_mem' := fun {x y} hx hy => by
        rw [Set.mem_ofPred_eq] at hx hy ⊢
        rw [map_add, LinearMap.add_comp, hx, hy, add_zero]
      zero_mem' := by rw [Set.mem_ofPred_eq, map_zero, LinearMap.zero_comp]
      smul_mem' := fun c x hx => by
        rw [Set.mem_ofPred_eq] at hx ⊢
        rw [map_smul, LinearMap.smul_comp, hx, smul_zero] }
  have h1 : Rel R N (b :: (List.replicate m 1 ++ [])) ≤ P := by
    refine rel_le fun l' c z => ?_
    change lev b (Base.nil R N) m _ ∘ₗ euler R N = 0
    cases m with
    | zero =>
      cases c with
      | there _ c => cases c
    | succ m =>
      cases c with
      | here a b' s => exact lev_here (Base.nil R N) m LinearMap.id z
      | there _ c => exact lev_there (Base.nil R N) (m + 1) LinearMap.id (fun z hz => ev_nil_rel hz) c z
  exact h1 hz

/-- Relations go to zero, upper source and upper target. -/
theorem lev_single_rel {b n m : ℕ} {z : LamN R N ((b + 1) :: (List.replicate m 1 ++ [n]))}
    (hz : z ∈ Rel R N ((b + 1) :: (List.replicate m 1 ++ [n]))) :
    euler R N ∘ₗ lev (b + 1) (Base.single R N n) m z ∘ₗ euler R N = 0 := by
  let P : Submodule R (LamN R N ((b + 1) :: (List.replicate m 1 ++ [n]))) :=
    { carrier := {z | euler R N ∘ₗ lev (b + 1) (Base.single R N n) m z ∘ₗ euler R N = 0}
      add_mem' := fun {x y} hx hy => by
        rw [Set.mem_ofPred_eq] at hx hy ⊢
        rw [map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy, add_zero]
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, LinearMap.zero_comp, LinearMap.comp_zero]
      smul_mem' := fun c x hx => by
        rw [Set.mem_ofPred_eq] at hx ⊢
        rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, hx, smul_zero] }
  have h1 : Rel R N ((b + 1) :: (List.replicate m 1 ++ [n])) ≤ P := by
    refine rel_le fun l' c z => ?_
    change euler R N ∘ₗ lev (b + 1) (Base.single R N n) m _ ∘ₗ euler R N = 0
    cases m with
    | zero =>
      cases c with
      | here a b' s =>
        induction z using cons_induction with
        | add x y hx hy =>
          rw [map_add]
          refine (congrArg (fun φ => euler R N ∘ₗ φ ∘ₗ euler R N)
            (map_add (lev (b + 1) (Base.single R N n) 0) _ _)).trans ?_
          rw [LinearMap.add_comp, LinearMap.comp_add]
          exact (congrArg₂ (· + ·) hx hy).trans (add_zero _)
        | tmul x u =>
          rw [map_here]
          refine (congrArg (fun φ => euler R N ∘ₗ φ ∘ₗ euler R N) (lev_two (b + 1) n x u)).trans ?_
          rw [LinearMap.smul_comp, cop_comp_euler x ⟨x, mem_congr (by ring) x⟩ rfl,
            LinearMap.comp_smul, LinearMap.comp_smul, ← LinearMap.comp_assoc, euler_comp_euler,
            LinearMap.zero_comp, smul_zero, smul_zero]
      | there _ c =>
        exact lev_there (Base.single R N n) 0 (euler R N) (fun z hz => ev_single_rel hz) c z
    | succ m =>
      cases c with
      | here a b' s => exact lev_here (Base.single R N n) m (euler R N) z
      | there _ c =>
        exact lev_there (Base.single R N n) (m + 1) (euler R N) (fun z hz => ev_single_rel hz) c z
  exact h1 hz

/-! ### The kernels are the relations -/

lemma ev_mem_frmExt (B : Base R N l h) (m : ℕ) (z : LamN R N (List.replicate m 1 ++ l)) :
    ev B m z ∈ frmExt R N h := by
  induction m with
  | zero => exact Submodule.tmul_mem_baseChange_of_mem _ (B.mem z)
  | succ m ih =>
    induction z using cons_induction with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul v z =>
      rw [ev_tcons]
      exact Submodule.smul_mem _ _ (ih z)

lemma lin_isHomogeneous (v : ⋀[R]^1 (Fin N → R)) : (lin R N v).IsHomogeneous 1 := by
  rw [lin_apply]
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  rw [smul_eq_C_mul]
  exact (isHomogeneous_X R i).C_mul _

lemma ev_mem_frmDeg (B : Base R N l h) (m : ℕ) (z : LamN R N (List.replicate m 1 ++ l)) :
    ev B m z ∈ frmDeg R N m := by
  induction m with
  | zero =>
    exact Submodule.subset_span ⟨0, 1, _, rfl, isHomogeneous_one _ _, rfl⟩
  | succ m ih =>
    induction z using cons_induction with
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul v z =>
      rw [ev_tcons, mem_frmDeg]
      intro J
      rw [map_smul, smul_apply, smul_eq_mul, add_comm]
      exact (lin_isHomogeneous v).mul (mem_frmDeg.mp (ih z) J)

lemma ev_hg (B : Base R N l h) (m : ℕ) (z : LamN R N (List.replicate m 1 ++ l)) :
    Hg h m (ev B m z) := hg_iff.mpr ⟨ev_mem_frmExt B m z, ev_mem_frmDeg B m z⟩

lemma lev_typ {b : ℕ} (B : Base R N l h) {p : ℤ} (hp : p + b = N) (m : ℕ)
    (z : LamN R N (b :: (List.replicate m 1 ++ l))) : Typ p h m (lev b B m z) := by
  induction z using cons_induction with
  | add x y hx hy => rw [map_add]; exact hx.add hy
  | tmul y z =>
    have h1 := ev_hg B m z
    rw [lev_tcons]
    refine ⟨fun I J => ?_, fun I J hI => ?_, fun I J hJ => ?_⟩
    · rw [ent_actT_tmul]
      exact (h1.hom J).C_mul _
    · have h2 : Iᶜ.card ≠ b := by
        have : I.card ≤ N := by simpa using Finset.card_le_univ I
        rw [Finset.card_compl, Fintype.card_fin]
        omega
      rw [ent_actT_tmul, (mem_exteriorPower_iff _).mp y.2 _ h2, mul_zero, map_zero, zero_mul]
    · rw [ent_actT_tmul, h1.tgt J hJ, mul_zero]

/-- **Lower source, lower target**: `V^{⊗m} → S_m` has kernel `Rel`. -/
theorem ker_lo_lo {m : ℕ} {z : LamN R N (List.replicate m 1 ++ [])} :
    ev (Base.nil R N) m z = 0 ↔ z ∈ Rel R N (List.replicate m 1 ++ []) :=
  ⟨ev_ker _, ev_nil_rel⟩

/-- **Lower source, upper target**: `V^{⊗m} ⊗ ⋀^(1+n) → S_(m+1) ⊗ ⋀^n` has kernel `Rel`. -/
theorem ker_lo_up {n m : ℕ} {z : LamN R N (List.replicate m 1 ++ [1 + n])} :
    euler R N (ev (Base.single R N (1 + n)) m z) = 0 ↔
      z ∈ Rel R N (List.replicate m 1 ++ [1 + n]) := by
  refine ⟨fun hz => ?_, ev_single_rel⟩
  cases m with
  | zero =>
    exact ev_ker (Base.single R N (1 + n)) (koszul_exact_const (p := 1 + n) (by omega)
      (ev_mem_frmExt _ 0 z) (ev_mem_frmDeg _ 0 z) hz)
  | succ m =>
    obtain ⟨β, h1, h2, h3⟩ := koszul_exact_deg (ev_mem_frmExt _ (m + 1) z)
      (ev_mem_frmDeg _ (m + 1) z) hz
    rw [add_comm (1 + n) 1] at h1
    obtain ⟨w, rfl⟩ := ev_surj (Base.single R N (1 + (1 + n))) (hg_iff.mpr ⟨h1, h2⟩)
    obtain ⟨z', h4, h5⟩ := ev_cut_right (1 + n) m w
    have h6 : z - z' ∈ Rel R N (List.replicate (m + 1) 1 ++ [1 + n]) :=
      ev_ker (Base.single R N (1 + n)) (by rw [map_sub, h5, h3, sub_self])
    simpa using Submodule.add_mem _ h6 h4

/-- **Upper source, lower target.** -/
theorem ker_up_lo {b m : ℕ} (hb : 1 ≤ b)
    {z : LamN R N (b :: (List.replicate m 1 ++ []))} :
    lev b (Base.nil R N) m z ∘ₗ euler R N = 0 ↔ z ∈ Rel R N (b :: (List.replicate m 1 ++ [])) := by
  refine ⟨fun hz => ?_, lev_nil_rel⟩
  have hp : ((N : ℤ) - b) + b = N := by ring
  have h1 := lev_typ (Base.nil R N) hp m z
  cases m with
  | zero => exact lev_ker (Base.nil R N) (exact_right_zero h1 (by omega) hz)
  | succ m =>
    obtain ⟨Y, h2, h3⟩ := exact_right h1 hz
    obtain ⟨w, rfl⟩ := lev_surj (b := b + 1) (Base.nil R N) (by push_cast; ring) h2
    obtain ⟨z', h4, h5⟩ := lev_cut_left (Base.nil R N) b m w
    have h6 : z - z' ∈ Rel R N (b :: (List.replicate (m + 1) 1 ++ [])) :=
      lev_ker (Base.nil R N) (by rw [map_sub, h5, h3]; abel)
    simpa using Submodule.add_mem _ h6 h4

/-- **Upper source, upper target.** -/
theorem ker_up_up {b n m : ℕ} {z : LamN R N ((b + 1) :: (List.replicate m 1 ++ [n]))} :
    euler R N ∘ₗ lev (b + 1) (Base.single R N n) m z ∘ₗ euler R N = 0 ↔
      z ∈ Rel R N ((b + 1) :: (List.replicate m 1 ++ [n])) := by
  refine ⟨fun hz => ?_, lev_single_rel⟩
  have hp : ((N : ℤ) - (b + 1 : ℕ)) + (b + 1 : ℕ) = N := by ring
  have h1 := lev_typ (Base.single R N n) hp m z
  cases m with
  | zero =>
    obtain ⟨x, hx⟩ := exact_both_zero hp h1 hz
    obtain ⟨z', h4, h5⟩ := lev_cut_two (b + 1) n x
    have h6 : z - z' ∈ Rel R N ((b + 1) :: (List.replicate 0 1 ++ [n])) :=
      lev_ker (Base.single R N n) (by rw [map_sub, h5, hx]; abel)
    simpa using Submodule.add_mem _ h6 h4
  | succ m =>
    obtain ⟨Y₁, Y₂, h2, h3, h7⟩ := exact_both n h1 hz
    obtain ⟨w₁, rfl⟩ := lev_surj (Base.single R N (1 + n)) hp
      (by rw [show ((1 + n : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring]; exact h2)
    obtain ⟨w₂, rfl⟩ := lev_surj (b := b + 1 + 1) (Base.single R N n) (by push_cast; ring) h3
    obtain ⟨z₁, h4, h5⟩ := lev_cut_right (b + 1) n m w₁
    obtain ⟨z₂, h8, h9⟩ := lev_cut_left (Base.single R N n) (b + 1) m w₂
    have h6 : z - (z₁ + z₂) ∈ Rel R N ((b + 1) :: (List.replicate (m + 1) 1 ++ [n])) :=
      lev_ker (Base.single R N n) (by rw [map_sub, map_add, h5, h9, h7]; abel)
    simpa using Submodule.add_mem _ h6 (Submodule.add_mem _ h4 h8)

/-- The same with `b ≥ 1` in place of `b + 1`. -/
theorem ker_up_up' {b n m : ℕ} (hb : 1 ≤ b) {z : LamN R N (b :: (List.replicate m 1 ++ [n]))} :
    euler R N ∘ₗ lev b (Base.single R N n) m z ∘ₗ euler R N = 0 ↔
      z ∈ Rel R N (b :: (List.replicate m 1 ++ [n])) := by
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  exact ker_up_up

end ThimblesProj
