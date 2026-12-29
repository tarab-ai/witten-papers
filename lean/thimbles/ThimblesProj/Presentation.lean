-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProj.Algebra

/-!
# The presentation of `B` by the arrows and the relations (R1), (R2)

A representation of the arrows in an `R`-linear category `𝒞` (`Rep R N 𝒞`) consists of objects
`X x`, `x` a vacuum, and linear maps

* `v j : V → Hom(X_j, X_(j+1))`,
* `a j : ⋀^(N-2k+1) V → Hom(X_(k-1), X_(N-k))`, `k = j + 1`,
* `b j : ⋀^(2k) V → Hom(X_(N-k), X_k)`, `k = j + 1`,

that satisfy (R1) (four cases) and (R2).  `presentation`: every representation extends in exactly
one way to a linear functor from the category `B` of the thimbles.  `stdRep`: the arrows of `B`
itself are a representation.
-/

universe u

open MvPolynomial Thimbles CategoryTheory
open scoped TensorProduct DirectSum

namespace ThimblesProj

variable {R : Type u} [CommRing R] {N : ℕ}

section
variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear R 𝒞]

/-- `a ⊗ b ↦ f a ≫ g b`. -/
noncomputable def comp2 {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {X Y Z : 𝒞} (f : A →ₗ[R] (X ⟶ Y)) (g : B →ₗ[R] (Y ⟶ Z)) : A ⊗[R] B →ₗ[R] (X ⟶ Z) :=
  TensorProduct.lift ((Linear.comp X Y Z).compl₁₂ f g)

lemma comp2_tmul {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {X Y Z : 𝒞} (f : A →ₗ[R] (X ⟶ Y)) (g : B →ₗ[R] (Y ⟶ Z)) (a : A) (b : B) :
    comp2 f g (a ⊗ₜ b) = f a ≫ g b := by
  simp [comp2]

end

lemma lin_ext_cons {h : ℕ} {l : List ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (f g : LamN R N (h :: l) →ₗ[R] M) (H : ∀ v z, f (tcons v z) = g (tcons v z))
    (x : LamN R N (h :: l)) : f x = g x := by
  induction x using cons_induction with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul v z => exact H v z

/-- A representation of the arrows of `B` with the relations (R1) in a linear category. -/
structure PreRep (R : Type u) [CommRing R] (N : ℕ) (𝒞 : Type*) [Category 𝒞] [Preadditive 𝒞]
    [Linear R 𝒞] where
  /-- the objects -/
  X : Vac N → 𝒞
  /-- the arrows `V : j → j + 1` -/
  v : ∀ (j : ℕ) (h : 2 * j < N) (h' : 2 * (j + 1) < N),
    ⋀[R]^1 (Fin N → R) →ₗ[R] (X (.lo j h) ⟶ X (.lo (j + 1) h'))
  /-- the arrows `⋀^(N-2k+1) : k - 1 → N - k`, `k = j + 1` -/
  a : ∀ (j : ℕ) (h : 2 * j < N) (h' : 2 * (j + 1) ≤ N),
    ⋀[R]^(1 + (N - 2 * (j + 1))) (Fin N → R) →ₗ[R] (X (.lo j h) ⟶ X (.up (j + 1) j.succ_pos h'))
  /-- the arrows `⋀^(2k) : N - k → k`, `k = j + 1` -/
  b : ∀ (j : ℕ) (h : 2 * (j + 1) ≤ N) (h' : 2 * (j + 1) < N),
    ⋀[R]^(2 * (j + 1)) (Fin N → R) →ₗ[R] (X (.up (j + 1) j.succ_pos h) ⟶ X (.lo (j + 1) h'))
  /-- (R1) for `j → j + 1 → j + 2` -/
  r1_vv : ∀ j h h' h'' (x : ⋀[R]^(1 + 1) (Fin N → R)),
    comp2 (v j h h') (v (j + 1) h' h'') (comul R _ 1 1 x) = 0
  /-- (R1) for `k - 2 → k - 1 → N - k`, `k = j + 2` -/
  r1_va : ∀ j h h' h'' (x : ⋀[R]^(1 + (1 + (N - 2 * (j + 1 + 1)))) (Fin N → R)),
    comp2 (v j h h') (a (j + 1) h' h'') (comul R _ 1 _ x) = 0
  /-- (R1) for `N - k → k → k + 1`, `k = j + 1` -/
  r1_bv : ∀ j h h' h'' (x : ⋀[R]^(2 * (j + 1) + 1) (Fin N → R)),
    comp2 (b j h h') (v (j + 1) h' h'') (comul R _ _ 1 x) = 0
  /-- (R1) for `N - k → k → N - (k + 1)`, `k = j + 1` -/
  r1_ba : ∀ j h h' h'' (x : ⋀[R]^(2 * (j + 1) + (1 + (N - 2 * (j + 1 + 1)))) (Fin N → R)),
    comp2 (b j h h') (a (j + 1) h' h'') (comul R _ _ _ x) = 0

/-- A representation of the arrows of `B` with the relations (R1) and (R2) in a linear category. -/
structure Rep (R : Type u) [CommRing R] (N : ℕ) (𝒞 : Type*) [Category 𝒞] [Preadditive 𝒞]
    [Linear R 𝒞] extends PreRep R N 𝒞 where
  /-- (R2): the product `k - 1 → N - k → k`, `k = j + 1`, is the contraction -/
  r2 : ∀ j h h' h'' (x : ⋀[R]^(1 + (N - 2 * (j + 1))) (Fin N → R))
    (y : ⋀[R]^(2 * (j + 1)) (Fin N → R)),
    a j h h' x ≫ b j h' h'' y = v j h h'' (kap R N _ _ x y)

section units
variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear R 𝒞]

lemma comp2_smul_left {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {X Y Z : 𝒞} (c : R) (f : A →ₗ[R] (X ⟶ Y)) (g : B →ₗ[R] (Y ⟶ Z)) :
    comp2 (c • f) g = c • comp2 f g :=
  TensorProduct.ext' fun a b => by
    rw [LinearMap.smul_apply, comp2_tmul, comp2_tmul, LinearMap.smul_apply, Linear.smul_comp]

/-- **The signs in (R2) can be absorbed**: if (R2) holds up to a unit `ε j` for each `j`, then it
holds after the arrows `b j : N - k → k`, `k = j + 1`, are multiplied by the inverse units. -/
noncomputable def Rep.ofUnits (ρ : PreRep R N 𝒞) (ε : ℕ → Rˣ)
    (h2 : ∀ j h h' h'' (x : ⋀[R]^(1 + (N - 2 * (j + 1))) (Fin N → R))
      (y : ⋀[R]^(2 * (j + 1)) (Fin N → R)),
      ρ.a j h h' x ≫ ρ.b j h' h'' y = (ε j : R) • ρ.v j h h'' (kap R N _ _ x y)) :
    Rep R N 𝒞 where
  X := ρ.X
  v := ρ.v
  a := ρ.a
  b j h h' := ((ε j)⁻¹ : Rˣ).val • ρ.b j h h'
  r1_vv := ρ.r1_vv
  r1_va := ρ.r1_va
  r1_bv j h h' h'' x := by
    rw [comp2_smul_left, LinearMap.smul_apply, ρ.r1_bv, smul_zero]
  r1_ba j h h' h'' x := by
    rw [comp2_smul_left, LinearMap.smul_apply, ρ.r1_ba, smul_zero]
  r2 j h h' h'' x y := by
    rw [LinearMap.smul_apply, Linear.comp_smul, h2, smul_smul, Units.inv_mul, one_smul]

end units

namespace Rep

variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear R 𝒞] (ρ : Rep R N 𝒞)

lemma _root_.ThimblesProj.Vac.two_e_lt (y : Vac N) : 2 * y.e < N := by
  cases y with
  | lo j h => exact h
  | up k h1 h2 => simp only [Vac.e]; omega

/-- The last step of a path: from the lower vacuum `y.e` to `y`. -/
noncomputable def last : (j : ℕ) → (hj : 2 * j < N) → (y : Vac N) → (h : j = y.e) →
    (LamN R N y.rl →ₗ[R] (ρ.X (.lo j hj) ⟶ ρ.X y))
  | _, _, .lo j' hj', rfl => LinearMap.toSpanSingleton R _ (𝟙 (ρ.X (.lo j' hj'))) ∘ₗ
      (nilE R N).toLinearMap
  | _, _, .up (k + 1) _ h2, rfl => lcons (LinearMap.flip
      (LinearMap.lsmul R _ ∘ₗ (nilE R N).toLinearMap) ∘ₗ ρ.a k (by omega) h2)
  | _, _, .up 0 h1 _, _ => absurd h1 (by omega)

/-- The product of the arrows along a path from the lower vacuum `j` to `y`. -/
noncomputable def walk : (m : ℕ) → (j : ℕ) → (hj : 2 * j < N) → (y : Vac N) → (h : j + m = y.e) →
    (LamN R N (List.replicate m 1 ++ y.rl) →ₗ[R] (ρ.X (.lo j hj) ⟶ ρ.X y))
  | 0, j, hj, y, h => ρ.last j hj y h
  | m + 1, j, hj, y, h => lcons ((Linear.comp _ _ _).compl₁₂
      (ρ.v j hj (by have := y.two_e_lt; omega)) (walk m (j + 1) (by have := y.two_e_lt; omega) y
        (by omega)))

/-- The product of the arrows along a path. -/
noncomputable def W : {x y : Vac N} → (π : Path x y) → LamN R N π.lst →ₗ[R] (ρ.X x ⟶ ρ.X y)
  | _, _, .step (.lo j hj) y m h => ρ.walk m j hj y h
  | _, _, .step (.up (k + 1) _ h2) y m h => lcons ((Linear.comp _ _ _).compl₁₂
      (ρ.b k h2 (by have := y.two_e_lt; simp only [Vac.s] at h; omega))
      (ρ.walk m (k + 1) (by have := y.two_e_lt; simp only [Vac.s] at h; omega) y h))
  | _, _, .step (.up 0 h1 _) _ _ _ => absurd h1 (by omega)
  | _, _, .one k h1 h2 => LinearMap.toSpanSingleton R _ (𝟙 (ρ.X (.up k h1 h2))) ∘ₗ
      (nilE R N).toLinearMap

/-! ### Computation rules -/

lemma last_lo (j : ℕ) (hj : 2 * j < N) (r : LamN R N []) :
    ρ.last j hj (.lo j hj) rfl r = nilE R N r • 𝟙 _ := rfl

lemma last_up (j : ℕ) (hj : 2 * j < N) (h1 : 1 ≤ j + 1) (h2 : 2 * (j + 1) ≤ N)
    (x : ⋀[R]^(1 + (N - 2 * (j + 1))) (Fin N → R)) (r : LamN R N []) :
    ρ.last j hj (.up (j + 1) h1 h2) rfl (tcons x r) = nilE R N r • ρ.a j hj h2 x :=
  lcons_tcons _ _ _

lemma walk_succ (m j : ℕ) (hj : 2 * j < N) (y : Vac N) (h : j + (m + 1) = y.e)
    (hj' : 2 * (j + 1) < N) (h' : j + 1 + m = y.e) (v : ⋀[R]^1 (Fin N → R))
    (z : LamN R N (List.replicate m 1 ++ y.rl)) :
    ρ.walk (m + 1) j hj y h (by exact tcons v z) = ρ.v j hj hj' v ≫ ρ.walk m (j + 1) hj' y h' z :=
  lcons_tcons _ _ _

lemma W_up (k : ℕ) (h1 : 1 ≤ k + 1) (h2 : 2 * (k + 1) ≤ N) (y : Vac N) (m : ℕ)
    (h : (Vac.up (k + 1) h1 h2).s + m = y.e) (hk : 2 * (k + 1) < N) (h' : k + 1 + m = y.e)
    (w : ⋀[R]^(2 * (k + 1)) (Fin N → R)) (z : LamN R N (List.replicate m 1 ++ y.rl)) :
    ρ.W (.step (.up (k + 1) h1 h2) y m h) (by exact tcons w z) =
      ρ.b k h2 hk w ≫ ρ.walk m (k + 1) hk y h' z := lcons_tcons _ _ _

/-! ### The relations go to zero -/

/-- An arrow `f` to the lower vacuum `j`, followed by a path. -/
noncomputable def pre {A : ℕ} {X : 𝒞} {j : ℕ} {hj : 2 * j < N}
    (f : ⋀[R]^A (Fin N → R) →ₗ[R] (X ⟶ ρ.X (.lo j hj))) (m : ℕ) (y : Vac N) (h : j + m = y.e) :
    LamN R N (A :: (List.replicate m 1 ++ y.rl)) →ₗ[R] (X ⟶ ρ.X y) :=
  lcons ((Linear.comp _ _ _).compl₁₂ f (ρ.walk m j hj y h))

lemma pre_tcons {A : ℕ} {X : 𝒞} {j : ℕ} {hj : 2 * j < N}
    (f : ⋀[R]^A (Fin N → R) →ₗ[R] (X ⟶ ρ.X (.lo j hj))) (m : ℕ) (y : Vac N) (h : j + m = y.e)
    (w : ⋀[R]^A (Fin N → R)) (z : LamN R N (List.replicate m 1 ++ y.rl)) :
    ρ.pre f m y h (tcons w z) = f w ≫ ρ.walk m j hj y h z := lcons_tcons _ _ _

/-- An arrow to `j` that satisfies (R1) with the next arrows, followed by a path, kills the
relations, if the paths that start in `j` do. -/
lemma pre_rel {A : ℕ} {X : 𝒞} {j : ℕ} {hj : 2 * j < N}
    (f : ⋀[R]^A (Fin N → R) →ₗ[R] (X ⟶ ρ.X (.lo j hj)))
    (hv : ∀ h' (x : ⋀[R]^(A + 1) (Fin N → R)), comp2 f (ρ.v j hj h') (comul R _ A 1 x) = 0)
    (ha : ∀ h' (x : ⋀[R]^(A + (1 + (N - 2 * (j + 1)))) (Fin N → R)),
      comp2 f (ρ.a j hj h') (comul R _ A _ x) = 0)
    (m : ℕ) (y : Vac N) (h : j + m = y.e)
    (ih : ∀ z ∈ Rel R N (List.replicate m 1 ++ y.rl), ρ.walk m j hj y h z = 0)
    {z : LamN R N (A :: (List.replicate m 1 ++ y.rl))}
    (hz : z ∈ Rel R N (A :: (List.replicate m 1 ++ y.rl))) : ρ.pre f m y h z = 0 := by
  have h1 : Rel R N (A :: (List.replicate m 1 ++ y.rl)) ≤ LinearMap.ker (ρ.pre f m y h) := by
    refine rel_le fun l' c z => ?_
    rw [LinearMap.mem_ker]
    have hthere : ∀ {l' : List ℕ} (c : Cut l' (List.replicate m 1 ++ y.rl)) (z : LamN R N (A :: l')),
        ρ.pre f m y h ((Cut.there A c).map R (Fin N → R) z) = 0 := by
      intro l' c z
      induction z using cons_induction with
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
      | tmul w z => rw [map_there, pre_tcons, ih _ (cut_mem_rel _ _), Limits.comp_zero]
    cases m with
    | zero =>
      cases y with
      | lo j' hj' =>
        cases c with
        | there _ c => cases c
      | up k h1 h2 =>
        cases c with
        | there _ c => exact hthere c z
        | here a b s =>
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          obtain rfl : j = k := h
          have h3 : ∀ (u : LamN R N []) t, ((ρ.pre f 0 (.up (j + 1) h1 h2) rfl) ∘ₗ
              (by exact two u)) t = (nilE R N u • comp2 f (ρ.a j hj h2)) t := by
            intro u t
            refine LinearMap.congr_fun (TensorProduct.ext' fun w x => ?_) t
            refine Eq.trans ?_ (congrArg (fun g => nilE R N u • g)
              (comp2_tmul f (ρ.a j hj h2) w x)).symm
            refine (congrArg (ρ.pre f 0 (.up (j + 1) h1 h2) rfl) (two_tmul u w x)).trans ?_
            refine (ρ.pre_tcons f 0 (.up (j + 1) h1 h2) rfl w (tcons x u)).trans ?_
            refine (congrArg (fun g => f w ≫ g) (ρ.last_up j hj h1 h2 x u)).trans ?_
            rw [Linear.comp_smul]
          refine lin_ext_cons ((ρ.pre f 0 (.up (j + 1) h1 h2) rfl) ∘ₗ
            (Cut.here A (1 + (N - 2 * (j + 1))) []).map R (Fin N → R)) 0 (fun x u => ?_) z
          refine (congrArg (ρ.pre f 0 (.up (j + 1) h1 h2) rfl) (map_here _ _ _ x u)).trans ?_
          refine (h3 u _).trans ?_
          rw [LinearMap.smul_apply, ha, smul_zero, LinearMap.zero_apply]
    | succ m =>
      change Cut l' (A :: 1 :: (List.replicate m 1 ++ y.rl)) at c
      cases c with
      | there _ c => exact hthere c z
      | here a b s =>
        have hj' : 2 * (j + 1) < N := by have := y.two_e_lt; omega
        have h3 : ∀ (u : LamN R N (List.replicate m 1 ++ y.rl)) t,
            ((ρ.pre f (m + 1) y h) ∘ₗ (by exact two u)) t =
              ((Linear.rightComp R X (ρ.walk m (j + 1) hj' y (by omega) u)) ∘ₗ
                comp2 f (ρ.v j hj hj')) t := by
          intro u t
          refine LinearMap.congr_fun (TensorProduct.ext' fun w x => ?_) t
          rw [LinearMap.comp_apply, two_tmul, LinearMap.comp_apply, comp2_tmul]
          refine (ρ.pre_tcons f (m + 1) y h w (tcons x u)).trans ?_
          refine (congrArg (fun g => f w ≫ g)
            (ρ.walk_succ m j hj y h hj' (by omega) x u)).trans ?_
          exact (Category.assoc _ _ _).symm
        refine lin_ext_cons ((ρ.pre f (m + 1) y h) ∘ₗ
          (Cut.here A 1 (List.replicate m 1 ++ y.rl)).map R (Fin N → R)) 0 (fun x u => ?_) z
        refine (congrArg (ρ.pre f (m + 1) y h) (map_here _ _ _ x u)).trans ?_
        refine (h3 u _).trans ?_
        rw [LinearMap.comp_apply, hv, map_zero, LinearMap.zero_apply]
  exact h1 hz

lemma walk_rel (m j : ℕ) (hj : 2 * j < N) (y : Vac N) (h : j + m = y.e)
    {z : LamN R N (List.replicate m 1 ++ y.rl)} (hz : z ∈ Rel R N (List.replicate m 1 ++ y.rl)) :
    ρ.walk m j hj y h z = 0 := by
  induction m generalizing j with
  | zero =>
    have h1 : Rel R N (List.replicate 0 1 ++ y.rl) ≤ ⊥ := by
      refine rel_le fun l' c z => ?_
      cases y with
      | lo j' hj' => cases c
      | up k h1 h2 =>
        cases c with
        | there _ c => cases c
    rw [(Submodule.mem_bot R).mp (h1 hz), map_zero]
  | succ m ih =>
    have hj' : 2 * (j + 1) < N := by have := y.two_e_lt; omega
    exact ρ.pre_rel (ρ.v j hj hj') (fun h' x => ρ.r1_vv j hj hj' h' x)
      (fun h' x => ρ.r1_va j hj hj' h' x) m y (by omega) (fun z hz => ih _ _ _ hz) hz

/-- The products along the paths satisfy all splitting relations. -/
theorem W_rel {x y : Vac N} (π : Path x y) {z : LamN R N π.lst} (hz : z ∈ Rel R N π.lst) :
    ρ.W π z = 0 := by
  cases π with
  | one k h1 h2 =>
    rw [(mem_rel_nil z).mp hz]
    exact map_zero (ρ.W (Path.one k h1 h2))
  | step x y m h =>
    cases x with
    | lo j hj => exact ρ.walk_rel m j hj y h hz
    | up k h1 h2 =>
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hk : 2 * (k + 1) < N := by have := y.two_e_lt; simp only [Vac.s] at h; omega
      exact ρ.pre_rel (ρ.b k h2 hk) (fun h' x => ρ.r1_bv k h2 hk h' x)
        (fun h' x => ρ.r1_ba k h2 hk h' x) m y h (fun z hz => ρ.walk_rel _ _ _ _ _ hz) hz

/-! ### Products -/

lemma walk_mul (c : ℕ) (y z : Vac N) (h' : y.s + c = z.e)
    (v : LamN R N (y.ll ++ (List.replicate c 1 ++ z.rl))) (a j : ℕ) (hj : 2 * j < N)
    (h : j + a = y.e) (h'' : j + (c + y.g + a) = z.e)
    (w : LamN R N (List.replicate a 1 ++ y.rl)) :
    ρ.walk (c + y.g + a) j hj z h'' (carry a (bot y v) w) =
      ρ.walk a j hj y h w ≫ ρ.W (.step y z c h') v := by
  induction a generalizing j with
  | zero =>
    cases y with
    | lo j' hj' =>
      obtain rfl : j = j' := h
      refine (map_smul (ρ.walk c j hj z h') (nilE R N w) v).trans ?_
      change _ = (nilE R N w • 𝟙 _) ≫ ρ.walk c j hj z h' v
      rw [Linear.smul_comp, Category.id_comp]
      rfl
    | up k h1 h2 =>
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain rfl : j = k := h
      have hk : 2 * (j + 1) < N := by have := z.two_e_lt; simp only [Vac.s] at h'; omega
      change LamN R N (2 * (j + 1) :: (List.replicate c 1 ++ z.rl)) at v
      change LamN R N ((1 + (N - 2 * (j + 1))) :: []) at w
      change ρ.walk (c + 1) j hj z h'' (by exact con _ _ _ v w) =
        ρ.last j hj (.up (j + 1) h1 h2) rfl w ≫ ρ.W (.step (.up (j + 1) h1 h2) z c h') v
      induction v using cons_induction with
      | add v v' hv hv' =>
        rw [map_add, LinearMap.add_apply]
        refine (map_add (ρ.walk (c + 1) j hj z h'') _ _).trans ((congrArg₂ (· + ·) hv hv').trans ?_)
        rw [← Preadditive.comp_add]
        exact congrArg _ (map_add (ρ.W (.step (.up (j + 1) h1 h2) z c h')) v v').symm
      | tmul y' v =>
        refine lin_ext_cons ((ρ.walk (c + 1) j hj z h'') ∘ₗ (by exact con _ _ _ (tcons y' v)))
          ((Linear.rightComp R _ (ρ.W (.step (.up (j + 1) h1 h2) z c h') (by exact tcons y' v))) ∘ₗ
            ρ.last j hj (.up (j + 1) h1 h2) rfl) (fun x r => ?_) w
        refine (congrArg (ρ.walk (c + 1) j hj z h'') (con_tcons _ _ _ y' v x r)).trans ?_
        refine Eq.trans ?_ (congrArg (fun g => g ≫ ρ.W (.step (.up (j + 1) h1 h2) z c h')
          (by exact tcons y' v)) (ρ.last_up j hj h1 h2 x r)).symm
        refine (map_smul (ρ.walk (c + 1) j hj z h'') _ _).trans ?_
        rw [Linear.smul_comp]
        refine congrArg (fun g => nilE R N r • g) ?_
        refine (ρ.walk_succ c j hj z h'' hk (by simpa [Vac.s] using h') _ v).trans ?_
        refine Eq.trans ?_ (congrArg (fun g => ρ.a j hj h2 x ≫ g)
          (ρ.W_up j h1 h2 z c h' hk h' y' v)).symm
        rw [← Category.assoc, ρ.r2]
  | succ a ih =>
    have hj' : 2 * (j + 1) < N := by have := y.two_e_lt; omega
    change LamN R N (1 :: (List.replicate a 1 ++ y.rl)) at w
    induction w using cons_induction with
    | add w w' hw hw' =>
      rw [map_add]
      refine (map_add (ρ.walk (c + y.g + (a + 1)) j hj z h'') _ _).trans
        ((congrArg₂ (· + ·) hw hw').trans ?_)
      rw [← Preadditive.add_comp]
      exact congrArg (fun g => g ≫ _) (map_add (ρ.walk (a + 1) j hj y h) w w').symm
    | tmul x w =>
      refine (ρ.walk_succ (c + y.g + a) j hj z h'' hj' (by omega) x
        (carry a (bot y v) w)).trans ?_
      refine Eq.trans ?_ (congrArg (fun g => g ≫ ρ.W (.step y z c h') v)
        (ρ.walk_succ a j hj y h hj' (by omega) x w)).symm
      rw [ih (j + 1) hj' (by omega) (by omega), Category.assoc]

/-- **The products of the finest terms go to compositions.** -/
theorem W_mul {x y z : Vac N} (π₁ : Path x y) (π₂ : Path y z) (u : LamN R N π₁.lst)
    (v : LamN R N π₂.lst) : ρ.W (π₁.comp π₂) (mul π₁ π₂ u v) = ρ.W π₁ u ≫ ρ.W π₂ v := by
  cases π₁ with
  | step x y a h =>
    cases π₂ with
    | step y z c h' =>
      have h3 := y.e_add_g
      cases x with
      | lo j hj => exact ρ.walk_mul c y z h' v a j hj h (by simp only [Vac.s] at h; omega) u
      | up k h1 h2 =>
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hk : 2 * (k + 1) < N := by have := y.two_e_lt; simp only [Vac.s] at h; omega
        have h'' : k + 1 + (c + y.g + a) = z.e := by simp only [Vac.s] at h; omega
        change LamN R N (2 * (k + 1) :: (List.replicate a 1 ++ y.rl)) at u
        refine lin_ext_cons ((ρ.W (.step (.up (k + 1) h1 h2) z (c + y.g + a) h'')) ∘ₗ
          (by exact under (.up (k + 1) h1 h2) (carry a (bot y v))))
          ((Linear.rightComp R _ (ρ.W (.step y z c h') v)) ∘ₗ
            (by exact ρ.W (.step (.up (k + 1) h1 h2) y a h))) (fun w u => ?_) u
        refine (ρ.W_up k h1 h2 z (c + y.g + a) h'' hk h'' w (carry a (bot y v) u)).trans ?_
        refine Eq.trans ?_ (congrArg (fun g => g ≫ ρ.W (.step y z c h') v)
          (ρ.W_up k h1 h2 y a h hk h w u)).symm
        rw [ρ.walk_mul c y z h' v a (k + 1) hk h h'' u, Category.assoc]
    | one k h1 h2 =>
      refine (map_smul (ρ.W (.step x (.up k h1 h2) a h)) (nilE R N v) u).trans ?_
      change _ = ρ.W (.step x (.up k h1 h2) a h) u ≫ (nilE R N v • 𝟙 _)
      rw [Linear.comp_smul, Category.comp_id]
  | one k h1 h2 =>
    cases π₂ with
    | step y z c h' =>
      refine (map_smul (ρ.W (.step (.up k h1 h2) z c h')) (nilE R N u) v).trans ?_
      change _ = (nilE R N u • 𝟙 _) ≫ ρ.W (.step (.up k h1 h2) z c h') v
      rw [Linear.smul_comp, Category.id_comp]
    | one k h1 h2 =>
      change (nilE R N u * nilE R N v) • 𝟙 (ρ.X (.up k h1 h2)) = (nilE R N u • 𝟙 _) ≫ (nilE R N v • 𝟙 _)
      rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]

end Rep

/-! ### The arrows of `B` -/

/-- The class of an element of the finest term in `B(x, y)`. -/
noncomputable def cls {x y : Vac N} (π : Path x y) :
    LamN R N π.lst →ₗ[R] (Thim.mk (R := R) x ⟶ Thim.mk y) :=
  (DirectSum.lof R _ (fun π : Path x y => Quo R N π.lst) π : _ →ₗ[R] BHom R x y) ∘ₗ
    (Rel R N π.lst).mkQ

lemma cls_mul {x y z : Vac N} (π₁ : Path x y) (π₂ : Path y z) (u : LamN R N π₁.lst)
    (v : LamN R N π₂.lst) : cls π₁ u ≫ cls π₂ v = cls (π₁.comp π₂) (mul π₁ π₂ u v) :=
  bcomp_lof π₁ π₂ _ _

lemma cls_rel {x y : Vac N} (π : Path x y) {u : LamN R N π.lst} (hu : u ∈ Rel R N π.lst) :
    cls π u = 0 := by
  rw [cls, LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hu]
  exact map_zero _

/-- The tensor `x ⊗ 1` in `Lam [n] = ⋀^n ⊗ R`. -/
noncomputable def sgl (R : Type u) [CommRing R] (N n : ℕ) :
    ⋀[R]^n (Fin N → R) →ₗ[R] LamN R N [n] := tcons.flip ((nilE R N).symm 1)

/-- The path `j → j + 1`. -/
abbrev pV (j : ℕ) (h : 2 * j < N) (h' : 2 * (j + 1) < N) : Path (Vac.lo j h) (Vac.lo (j + 1) h') :=
  .step _ _ 1 rfl

/-- The path `k - 1 → N - k`, `k = j + 1`. -/
abbrev pA (j : ℕ) (h : 2 * j < N) (h' : 2 * (j + 1) ≤ N) :
    Path (Vac.lo j h) (Vac.up (j + 1) j.succ_pos h') := .step _ _ 0 rfl

/-- The path `N - k → k`, `k = j + 1`. -/
abbrev pB (j : ℕ) (h : 2 * (j + 1) ≤ N) (h' : 2 * (j + 1) < N) :
    Path (Vac.up (j + 1) j.succ_pos h) (Vac.lo (j + 1) h') := .step _ _ 0 rfl

/-- The arrow `V : j → j + 1` of `B`. -/
noncomputable def arV (R : Type u) [CommRing R] {N : ℕ} (j : ℕ) (h : 2 * j < N)
    (h' : 2 * (j + 1) < N) : ⋀[R]^1 (Fin N → R) →ₗ[R]
      (Thim.mk (R := R) (Vac.lo j h) ⟶ Thim.mk (Vac.lo (j + 1) h')) :=
  cls (pV j h h') ∘ₗ sgl R N 1

/-- The arrow `⋀^(N-2k+1) : k - 1 → N - k` of `B`, `k = j + 1`. -/
noncomputable def arA (R : Type u) [CommRing R] {N : ℕ} (j : ℕ) (h : 2 * j < N)
    (h' : 2 * (j + 1) ≤ N) : ⋀[R]^(1 + (N - 2 * (j + 1))) (Fin N → R) →ₗ[R]
      (Thim.mk (R := R) (Vac.lo j h) ⟶ Thim.mk (Vac.up (j + 1) j.succ_pos h')) :=
  cls (pA j h h') ∘ₗ sgl R N _

/-- The arrow `⋀^(2k) : N - k → k` of `B`, `k = j + 1`. -/
noncomputable def arB (R : Type u) [CommRing R] {N : ℕ} (j : ℕ) (h : 2 * (j + 1) ≤ N)
    (h' : 2 * (j + 1) < N) : ⋀[R]^(2 * (j + 1)) (Fin N → R) →ₗ[R]
      (Thim.mk (R := R) (Vac.up (j + 1) j.succ_pos h) ⟶ Thim.mk (Vac.lo (j + 1) h')) :=
  cls (pB j h h') ∘ₗ sgl R N _

lemma arV_comp (j : ℕ) (h : 2 * j < N) (h' : 2 * (j + 1) < N) (z : Vac N) (m : ℕ)
    (hz : (Vac.lo (j + 1) h').s + m = z.e) (hz' : (Vac.lo j h).s + (m + 1) = z.e)
    (w : ⋀[R]^1 (Fin N → R)) (v : LamN R N (List.replicate m 1 ++ z.rl)) :
    arV R j h h' w ≫ cls (.step (Vac.lo (j + 1) h') z m hz) v =
      cls (.step (Vac.lo j h) z (m + 1) hz') (by exact tcons w v) := by
  refine (cls_mul (pV j h h') (.step (Vac.lo (j + 1) h') z m hz) _ v).trans ?_
  refine congrArg (cls (.step (Vac.lo j h) z (m + 1) hz')) ?_
  refine Eq.trans (b := (by exact tcons w (nilE R N ((nilE R N).symm 1) • v))) rfl ?_
  rw [LinearEquiv.apply_symm_apply, one_smul]

lemma arB_comp (j : ℕ) (h : 2 * (j + 1) ≤ N) (h' : 2 * (j + 1) < N) (z : Vac N) (m : ℕ)
    (hz : (Vac.lo (j + 1) h').s + m = z.e) (hz' : (Vac.up (j + 1) j.succ_pos h).s + m = z.e)
    (w : ⋀[R]^(2 * (j + 1)) (Fin N → R)) (v : LamN R N (List.replicate m 1 ++ z.rl)) :
    arB R j h h' w ≫ cls (.step (Vac.lo (j + 1) h') z m hz) v =
      cls (.step (Vac.up (j + 1) j.succ_pos h) z m hz') (by exact tcons w v) := by
  refine (cls_mul (pB j h h') (.step (Vac.lo (j + 1) h') z m hz) _ v).trans ?_
  refine congrArg (cls (.step (Vac.up (j + 1) j.succ_pos h) z m hz')) ?_
  refine Eq.trans (b := (by exact tcons w (nilE R N ((nilE R N).symm 1) • v))) rfl ?_
  rw [LinearEquiv.apply_symm_apply, one_smul]

lemma mul_pA_pB (j : ℕ) (h : 2 * j < N) (h' : 2 * (j + 1) ≤ N) (h'' : 2 * (j + 1) < N)
    (x : ⋀[R]^(1 + (N - 2 * (j + 1))) (Fin N → R)) (y : ⋀[R]^(2 * (j + 1)) (Fin N → R)) :
    mul (pA j h h') (pB j h' h'') (sgl R N _ x) (sgl R N _ y) =
      (by exact sgl R N 1 (kap R N _ _ x y)) := by
  refine Eq.trans (con_tcons _ _ [] y ((nilE R N).symm 1) x ((nilE R N).symm 1)) ?_
  rw [LinearEquiv.apply_symm_apply, one_smul]
  rfl

/-- **The arrows of `B` satisfy (R1) and (R2).** -/
noncomputable def stdRep (R : Type u) [CommRing R] (N : ℕ) : Rep R N (Thim R N) where
  X := Thim.mk
  v := arV R
  a := arA R
  b := arB R
  r1_vv j h h' h'' x := by
    have h1 : comp2 (arV R j h h') (arV R (j + 1) h' h'') =
        cls (Path.step (.lo j h) (.lo (j + 1 + 1) h'') 2 rfl) ∘ₗ (by exact two ((nilE R N).symm 1)) :=
      TensorProduct.ext' fun w x => ((comp2_tmul _ _ w x).trans
        (arV_comp j h h' (.lo (j + 1 + 1) h'') 1 rfl rfl w (sgl R N _ x))).trans
          (congrArg (cls (Path.step (.lo j h) (.lo (j + 1 + 1) h'') 2 rfl)) (two_tmul _ w x).symm)
    exact (LinearMap.congr_fun h1 _).trans (cls_rel _ (two_comul_mem_rel x _))
  r1_va j h h' h'' x := by
    have h1 : comp2 (arV R j h h') (arA R (j + 1) h' h'') =
        cls (Path.step (.lo j h) (.up (j + 1 + 1) (j + 1).succ_pos h'') 1 rfl) ∘ₗ (by exact two ((nilE R N).symm 1)) :=
      TensorProduct.ext' fun w x => ((comp2_tmul _ _ w x).trans
        (arV_comp j h h' (.up (j + 1 + 1) (j + 1).succ_pos h'') 0 rfl rfl w (sgl R N _ x))).trans
          (congrArg (cls (Path.step (.lo j h) (.up (j + 1 + 1) (j + 1).succ_pos h'') 1 rfl)) (two_tmul _ w x).symm)
    exact (LinearMap.congr_fun h1 _).trans (cls_rel _ (two_comul_mem_rel x _))
  r1_bv j h h' h'' x := by
    have h1 : comp2 (arB R j h h') (arV R (j + 1) h' h'') =
        cls (Path.step (.up (j + 1) j.succ_pos h) (.lo (j + 1 + 1) h'') 1 rfl) ∘ₗ (by exact two ((nilE R N).symm 1)) :=
      TensorProduct.ext' fun w x => ((comp2_tmul _ _ w x).trans
        (arB_comp j h h' (.lo (j + 1 + 1) h'') 1 rfl rfl w (sgl R N _ x))).trans
          (congrArg (cls (Path.step (.up (j + 1) j.succ_pos h) (.lo (j + 1 + 1) h'') 1 rfl)) (two_tmul _ w x).symm)
    exact (LinearMap.congr_fun h1 _).trans (cls_rel _ (two_comul_mem_rel x _))
  r1_ba j h h' h'' x := by
    have h1 : comp2 (arB R j h h') (arA R (j + 1) h' h'') =
        cls (Path.step (.up (j + 1) j.succ_pos h) (.up (j + 1 + 1) (j + 1).succ_pos h'') 0 rfl) ∘ₗ (by exact two ((nilE R N).symm 1)) :=
      TensorProduct.ext' fun w x => ((comp2_tmul _ _ w x).trans
        (arB_comp j h h' (.up (j + 1 + 1) (j + 1).succ_pos h'') 0 rfl rfl w (sgl R N _ x))).trans
          (congrArg (cls (Path.step (.up (j + 1) j.succ_pos h) (.up (j + 1 + 1) (j + 1).succ_pos h'') 0 rfl)) (two_tmul _ w x).symm)
    exact (LinearMap.congr_fun h1 _).trans (cls_rel _ (two_comul_mem_rel x _))
  r2 j h h' h'' x y := (cls_mul (pA j h h') (pB j h' h'') _ _).trans
    (congrArg (cls (pV j h h'')) (mul_pA_pB j h h' h'' x y))

/-! ### The universal property -/

section universal
variable {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear R 𝒞]

/-- A family of linear maps `B(x, y) → Hom(X_x, X_y)` that takes units to identities, products to
compositions, and the arrows of `B` to the given arrows. -/
structure Rep.IsExt (ρ : Rep R N 𝒞)
    (φ : ∀ x y : Vac N, (Thim.mk (R := R) x ⟶ Thim.mk y) →ₗ[R] (ρ.X x ⟶ ρ.X y)) : Prop where
  one : ∀ x, φ x x (𝟙 _) = 𝟙 _
  comp : ∀ {x y z : Vac N} (f : Thim.mk (R := R) x ⟶ Thim.mk y) (g : Thim.mk y ⟶ Thim.mk z),
    φ x z (f ≫ g) = φ x y f ≫ φ y z g
  v : ∀ j h h' w, φ _ _ ((stdRep R N).v j h h' w) = ρ.v j h h' w
  a : ∀ j h h' w, φ _ _ ((stdRep R N).a j h h' w) = ρ.a j h h' w
  b : ∀ j h h' w, φ _ _ ((stdRep R N).b j h h' w) = ρ.b j h h' w

namespace Rep
variable (ρ : Rep R N 𝒞)

/-- The extension of a representation to `B`. -/
noncomputable def ext (x y : Vac N) : (Thim.mk (R := R) x ⟶ Thim.mk y) →ₗ[R] (ρ.X x ⟶ ρ.X y) :=
  (DirectSum.toModule R _ _ fun π => (Rel R N π.lst).liftQ (ρ.W π) fun _ hu =>
    LinearMap.mem_ker.mpr (ρ.W_rel π hu) : BHom R x y →ₗ[R] _)

lemma ext_cls {x y : Vac N} (π : Path x y) (u : LamN R N π.lst) :
    ρ.ext x y (cls π u) = ρ.W π u := by
  change DirectSum.toModule R _ _ _ (DirectSum.lof R _ (fun π : Path x y => Quo R N π.lst) π
    (Submodule.Quotient.mk u)) = _
  rw [DirectSum.toModule_lof]
  rfl

/-- Every element of `B(x, y)` is `0` or a class. -/
lemma _root_.ThimblesProj.exists_cls {x y : Vac N} (f : Thim.mk (R := R) x ⟶ Thim.mk y) :
    f = 0 ∨ ∃ (π : Path x y) (u : LamN R N π.lst), f = cls π u := by
  rcases isEmpty_or_nonempty (Path x y) with h | ⟨⟨π⟩⟩
  · exact Or.inl (DFinsupp.ext fun π => (h.false π).elim)
  · have key : ∀ f : BHom R x y, ∃ u : LamN R N π.lst, f = DirectSum.lof R _
        (fun π : Path x y => Quo R N π.lst) π (Submodule.Quotient.mk u) := by
      intro f
      obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (f π)
      refine ⟨u, DFinsupp.ext fun π' => ?_⟩
      obtain rfl := Subsingleton.elim π π'
      rw [DirectSum.lof_apply]
      exact hu.symm
    obtain ⟨u, hu⟩ := key f
    exact Or.inr ⟨π, u, hu⟩

theorem ext_isExt : ρ.IsExt ρ.ext where
  one x := by
    have h1 : 𝟙 (Thim.mk (R := R) x) = cls (Path.refl x) (unitL R x) := rfl
    rw [h1, ext_cls]
    cases x with
    | lo j h =>
      change nilE R N ((nilE R N).symm 1) • 𝟙 (ρ.X _) = _
      rw [LinearEquiv.apply_symm_apply, one_smul]
      rfl
    | up k h1 h2 =>
      change nilE R N ((nilE R N).symm 1) • 𝟙 (ρ.X _) = _
      rw [LinearEquiv.apply_symm_apply, one_smul]
  comp {x y z} f g := by
    rcases exists_cls f with rfl | ⟨π₁, u, rfl⟩
    · rw [Limits.zero_comp, map_zero, map_zero, Limits.zero_comp]
    · rcases exists_cls g with rfl | ⟨π₂, v, rfl⟩
      · rw [Limits.comp_zero, map_zero, map_zero, Limits.comp_zero]
      · rw [cls_mul, ext_cls, ext_cls, ext_cls, W_mul]
  v j h h' w := by
    refine (ρ.ext_cls (pV j h h') _).trans ?_
    refine (ρ.walk_succ 0 j h (.lo (j + 1) h') rfl h' rfl w ((nilE R N).symm 1)).trans ?_
    change ρ.v j h h' w ≫ (nilE R N ((nilE R N).symm 1) • 𝟙 _) = _
    rw [LinearEquiv.apply_symm_apply, one_smul, Category.comp_id]
  a j h h' w := by
    refine (ρ.ext_cls (pA j h h') _).trans ?_
    refine (ρ.last_up j h j.succ_pos h' w ((nilE R N).symm 1)).trans ?_
    rw [LinearEquiv.apply_symm_apply, one_smul]
  b j h h' w := by
    refine (ρ.ext_cls (pB j h h') _).trans ?_
    refine (ρ.W_up j j.succ_pos h (.lo (j + 1) h') 0 rfl h' rfl w ((nilE R N).symm 1)).trans ?_
    change ρ.b j h h' w ≫ (nilE R N ((nilE R N).symm 1) • 𝟙 _) = _
    rw [LinearEquiv.apply_symm_apply, one_smul, Category.comp_id]

section unique
variable {ρ} {φ : ∀ x y : Vac N, (Thim.mk (R := R) x ⟶ Thim.mk y) →ₗ[R] (ρ.X x ⟶ ρ.X y)}

lemma IsExt.scalar (h : ρ.IsExt φ) (x : Vac N) (r : R) :
    φ x x (cls (Path.refl x) (r • unitL R x)) = r • 𝟙 _ := by
  rw [map_smul, map_smul]
  exact congrArg _ (h.one x)

lemma IsExt.walk (h : ρ.IsExt φ) (m j : ℕ) (hj : 2 * j < N) (y : Vac N) (hy : j + m = y.e)
    (z : LamN R N (List.replicate m 1 ++ y.rl)) :
    φ _ _ (cls (.step (.lo j hj) y m hy) z) = ρ.walk m j hj y hy z := by
  induction m generalizing j with
  | zero =>
    cases y with
    | lo j' hj' =>
      obtain rfl : j = j' := hy
      have h1 := h.scalar (.lo j hj) (nilE R N z)
      refine Eq.trans ?_ h1
      refine congrArg (fun u => φ _ _ (cls (.step (.lo j hj) (.lo j hj) 0 rfl) u)) ?_
      apply (nilE R N).injective
      refine Eq.trans ?_ (map_smul (nilE R N) _ _).symm
      refine Eq.trans ?_ (congrArg (fun r => nilE R N z • r) ((nilE R N).apply_symm_apply 1)).symm
      exact (mul_one _).symm
    | up k h1 h2 =>
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain rfl : j = k := hy
      refine lin_ext_cons (φ _ _ ∘ₗ (by exact cls (pA j hj h2)))
        (by exact ρ.last j hj (.up (j + 1) h1 h2) rfl) (fun x r => ?_) z
      refine Eq.trans ?_ (ρ.last_up j hj h1 h2 x r).symm
      refine Eq.trans ?_ (congrArg (fun g => nilE R N r • g) (h.a j hj h2 x))
      refine Eq.trans ?_ (map_smul (φ _ _) _ _)
      refine congrArg (φ _ _) ?_
      refine Eq.trans ?_ (map_smul (cls (pA j hj h2)) _ _)
      refine congrArg (cls (pA j hj h2)) ?_
      change tcons x r = nilE R N r • tcons x ((nilE R N).symm 1)
      rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
  | succ m ih =>
    have hj' : 2 * (j + 1) < N := by have := y.two_e_lt; omega
    refine lin_ext_cons (φ _ _ ∘ₗ (by exact cls (.step (.lo j hj) y (m + 1) hy)))
      (by exact ρ.walk (m + 1) j hj y hy) (fun w z => ?_) z
    refine Eq.trans ?_ (ρ.walk_succ m j hj y hy hj' (by omega) w z).symm
    refine Eq.trans ?_ (congrArg₂ (fun f g => f ≫ g) (h.v j hj hj' w)
      (ih (j + 1) hj' (by omega) z))
    refine Eq.trans ?_ (h.comp _ _)
    exact congrArg (φ _ _) (arV_comp j hj hj' y m _ hy w z).symm

lemma IsExt.eq (h : ρ.IsExt φ) : φ = ρ.ext := by
  funext x y
  refine LinearMap.ext fun f => ?_
  rcases exists_cls f with rfl | ⟨π, u, rfl⟩
  · rw [map_zero, map_zero]
  rw [ext_cls]
  cases π with
  | one k h1 h2 =>
    have h3 := h.scalar (.up k h1 h2) (nilE R N u)
    refine Eq.trans ?_ h3
    refine congrArg (fun u => φ _ _ (cls (.one k h1 h2) u)) ?_
    apply (nilE R N).injective
    refine Eq.trans ?_ (map_smul (nilE R N) _ _).symm
    refine Eq.trans ?_ (congrArg (fun r => nilE R N u • r) ((nilE R N).apply_symm_apply 1)).symm
    exact (mul_one _).symm
  | step x y m hm =>
    cases x with
    | lo j hj => exact h.walk m j hj y hm u
    | up k h1 h2 =>
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hk : 2 * (k + 1) < N := by have := y.two_e_lt; simp only [Vac.s] at hm; omega
      refine lin_ext_cons (φ _ _ ∘ₗ (by exact cls (.step (.up (k + 1) h1 h2) y m hm)))
        (by exact ρ.W (.step (.up (k + 1) h1 h2) y m hm)) (fun w z => ?_) u
      refine Eq.trans ?_ (ρ.W_up k h1 h2 y m hm hk hm w z).symm
      refine Eq.trans ?_ (congrArg₂ (fun f g => f ≫ g) (h.b k h2 hk w)
        (h.walk m (k + 1) hk y hm z))
      refine Eq.trans ?_ (h.comp _ _)
      exact congrArg (φ _ _) (arB_comp k h2 hk y m _ hm w z).symm

end unique

/-- **The presentation of `B`**: a representation of the arrows with the relations (R1) and (R2)
in a linear category extends in exactly one way to `B`. -/
theorem presentation : ∃! φ, ρ.IsExt φ := ⟨ρ.ext, ρ.ext_isExt, fun _ h => h.eq⟩

/-- The extension as a functor. -/
noncomputable def functor : Thim R N ⥤ 𝒞 where
  obj x := ρ.X x.vac
  map f := ρ.ext _ _ f
  map_id x := ρ.ext_isExt.one x.vac
  map_comp f g := ρ.ext_isExt.comp f g

end Rep
end universal

end ThimblesProj
