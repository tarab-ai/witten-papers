import E8Hom.Sem
import E8Hom.Chk
import E8Hom.Jac
/-! ℂ²⁴⁸ with the bracket of the tables is a Lie algebra; bracket-preserving maps are checked on generators. -/
namespace E8Hom
theorem rows_small : upTo 248 (fun i => Nat.blt (look 0 rowT i) (2^2976)) = true := by decide +kernel
theorem cell_ge {i j : ℕ} (h : 248 ≤ i ∨ 248 ≤ j) : cell i j = [] := by
  have : (look 0 rowT i >>> (12*j)) % 4096 = 0 := by
    by_cases hi : 248 ≤ i
    · rw [look_ge _ _ hi]; simp
    · have hj : 248 ≤ j := by omega
      have h1 := upTo_spec rows_small i (by omega)
      have h2 : look 0 rowT i < 2^2976 := Nat.le_of_ble_eq_true h1
      have h3 : look 0 rowT i < 2^(12*j) := lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h3]
  unfold cell; rw [this]; rfl
attribute [local irreducible] cell look gens

/-- The bracket, as a bilinear map. -/
noncomputable def B : E8 →ₗ[ℂ] E8 →ₗ[ℂ] E8 := lin fun i => lin fun j => sZ (cell i j)
theorem B_b (i j : ℕ) : B (b i) (b j) = sZ (cell i j) := by
  unfold B
  rw [lin_b]
  · exact lin_b _ (fun k hk => by rw [cell_ge (Or.inr hk)]; rfl) j
  · intro k hk; apply ext_b; intro j hj
    rw [lin_b _ (fun k hk => by rw [cell_ge (Or.inr hk)]; rfl), cell_ge (Or.inl hk)]; rfl
attribute [irreducible] B
theorem sem_br (l m a : SV ℤ) : sZ (br l m a) = B (sZ l) (sZ m) + sZ a :=
  sZ_bind (B.flip (sZ m)) (fun k => by
    rw [LinearMap.flip_apply]; exact (sZ_ap (B (b k)) (fun j => B_b k j) m).symm) l a
theorem s1 (k : ℕ) : sZ [(k,1)] = b k := by rw [sZ_cons, sZ_nil]; simp
theorem neg1 (l m : SV ℤ) (h : isZ (axpy (-1) l m) = true) : sZ l = sZ m := by
  have := isZ_sem h; rw [sZ_axpy] at this
  push_cast at this; rw [neg_smul, one_smul] at this
  exact (neg_add_eq_zero.mp this)

theorem skew (x y : E8) : B x y = - B y x := by
  have : B = - B.flip := by
    apply ext_b; intro i hi; apply ext_b; intro j hj
    have := isZ_sem (upTo_spec (upTo_spec kA i hi) j hj)
    rw [sZ_axpy] at this; push_cast at this; rw [one_smul] at this
    show B (b i) (b j) = -(B (b j) (b i)); rw [B_b, B_b]; exact eq_neg_of_add_eq_zero_left this
  have h := LinearMap.congr_fun (LinearMap.congr_fun this x) y
  exact h
theorem self (x : E8) : B x x = 0 := by
  have h := skew x x
  have h2 : (2:ℂ) • B x x = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The 16 generators generate. -/
theorem gen_ind (N : Submodule ℂ E8) (h : ∀ z ∈ gens, b z ∈ N) (hB : ∀ x ∈ N, ∀ y ∈ N, B x y ∈ N) (x : E8) :
    x ∈ N := by
  have key : ∀ k, k < 248 → b k ∈ N := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hc := upTo_spec kG k hk
      unfold cG at hc; rw [Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · exact h k (List.elem_iff.mp hc)
      · dsimp only at hc
        rw [Bool.and_eq_true, Bool.and_eq_true] at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        have h1 : (look (0,0) prT k).1 < k := Nat.le_of_ble_eq_true h1
        have h2 : (look (0,0) prT k).2 < k := Nat.le_of_ble_eq_true h2
        have m := hB _ (ih _ h1 (by omega)) _ (ih _ h2 (by omega))
        rw [B_b] at m
        revert h3 m
        rcases cell (look (0,0) prT k).1 (look (0,0) prT k).2 with _ | ⟨⟨j, c⟩, _ | ⟨q, t⟩⟩
        · intro h3; exact absurd h3 Bool.false_ne_true
        · intro h3 m
          rw [Bool.and_eq_true] at h3
          have hj := Nat.eq_of_beq_eq_true h3.1; subst hj
          have hc' := h3.2
          have m' : (c:ℂ) • b j ∈ N := by rw [sZ_cons, sZ_nil, add_zero] at m; exact m
          have hcc : c = 1 ∨ c = -1 := by
            revert hc'
            rcases c with (_|_|n)|(_|n)
            · intro e; exact absurd e Bool.false_ne_true
            · intro _; left; rfl
            · intro e; exact absurd e Bool.false_ne_true
            · intro _; right; rfl
            · intro e; exact absurd e Bool.false_ne_true
          rcases hcc with rfl | rfl
          · simpa using m'
          · simpa using m'
        · intro h3; exact absurd h3 Bool.false_ne_true
  rw [sum_b x]; exact N.sum_mem fun i _ => N.smul_mem _ (key i i.isLt)

/-- ad z is a derivation. -/
def Der (z : E8) : Prop := ∀ x y, B z (B x y) = B (B z x) y + B x (B z y)
theorem der_gen (z : ℕ) (hz : z ∈ gens) : Der (b z) := by
  have lt : ∀ i < 248, ∀ j < i, B (b z) (B (b i) (b j)) = B (B (b z) (b i)) (b j) + B (b i) (B (b z) (b j)) := by
    intro i hi j hj
    have := neg1 _ _ (upTo_spec (upTo_spec (kJ z hz) i hi) j hj)
    rw [sZ_ap (B (b z)) (fun j => B_b z j), sem_br, sem_br] at this
    rw [B_b i j, this, s1, s1, B_b, B_b, sZ_nil, add_zero]
  have all : ∀ i < 248, ∀ j < 248, B (b z) (B (b i) (b j)) = B (B (b z) (b i)) (b j) + B (b i) (B (b z) (b j)) := by
    intro i hi j hj
    rcases Nat.lt_trichotomy i j with h | h | h
    · have := lt j hj i h
      rw [skew (b i) (b j), map_neg, this, skew (B (b z) (b j)) (b i), skew (b j)]; abel
    · subst h; rw [self, map_zero, skew (B (b z) (b i)) (b i)]; abel
    · exact lt i hi j h
  intro x y
  have e : (LinearMap.compr₂ B (B (b z))) = B.comp (B (b z)) + (LinearMap.compl₂ B (B (b z))) := by
    apply ext_b; intro i hi; apply ext_b; intro j hj; exact all i hi j hj
  exact LinearMap.congr_fun (LinearMap.congr_fun e x) y
theorem jacobi (z : E8) : Der z := by
  let N : Submodule ℂ E8 :=
    { carrier := {z | Der z}
      zero_mem' := fun x y => by simp
      add_mem' := fun {u v} hu hv x y => by
        have := hu x y; have := hv x y; simp only [map_add, LinearMap.add_apply, *]; abel
      smul_mem' := fun c u hu x y => by
        have := hu x y; simp only [map_smul, LinearMap.smul_apply, *, smul_add] }
  refine gen_ind N der_gen ?_ z
  intro u hu v hv x y
  have hu : Der u := hu
  have hv : Der v := hv
  have e : ∀ t, B (B u v) t = B u (B v t) - B v (B u t) := fun t => by rw [hu v t]; abel
  rw [e, e, e, hv x y, hu x y]
  simp only [map_add, map_sub, LinearMap.sub_apply]
  rw [hu (B v x) y, hu x (B v y), hv (B u x) y, hv x (B u y)]; abel

noncomputable instance : LieRing E8 where
  bracket x y := B x y
  add_lie x y z := by show B (x+y) z = B x z + B y z; simp
  lie_add x y z := by show B x (y+z) = B x y + B x z; simp
  lie_self := self
  leibniz_lie x y z := jacobi x y z
noncomputable instance : LieAlgebra ℂ E8 where
  lie_smul c x y := by show B x (c • y) = c • B x y; simp
theorem lie_def (x y : E8) : ⁅x, y⁆ = B x y := rfl

/-- A linear map that respects brackets with the generators respects all brackets. -/
def Pres (F : E8 →ₗ[ℂ] E8) : Prop := ∀ x y, F (B x y) = B (F x) (F y)
theorem pres_of_gens (F : E8 →ₗ[ℂ] E8) (h : ∀ z ∈ gens, ∀ y, F (B (b z) y) = B (F (b z)) (F y)) : Pres F := by
  intro x
  let N : Submodule ℂ E8 :=
    { carrier := {x | ∀ y, F (B x y) = B (F x) (F y)}
      zero_mem' := fun y => by simp
      add_mem' := fun {u v} hu hv y => by
        have := hu y; have := hv y; simp only [map_add, LinearMap.add_apply, *]
      smul_mem' := fun c u hu y => by
        have := hu y; simp only [map_smul, LinearMap.smul_apply, *] }
  refine gen_ind N h ?_ x
  intro u hu v hv y
  have hu : ∀ y, F (B u y) = B (F u) (F y) := hu
  have hv : ∀ y, F (B v y) = B (F v) (F y) := hv
  have e : ∀ p q t, B (B p q) t = B p (B q t) - B q (B p t) := fun p q t => by rw [jacobi p q t]; abel
  rw [e, map_sub, hu, hv, hv, hu, hu v, e]
theorem eq_of_gens {F G : E8 →ₗ[ℂ] E8} (hF : Pres F) (hG : Pres G) (h : ∀ z ∈ gens, F (b z) = G (b z)) : F = G := by
  ext x
  refine gen_ind (LinearMap.eqLocus F G) h ?_ x
  intro u hu v hv
  have hu : F u = G u := hu
  have hv : F v = G v := hv
  show F (B u v) = G (B u v); rw [hF, hG, hu, hv]
end E8Hom
