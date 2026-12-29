-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProj.Kernel

/-!
# The vacua, the finest terms, their products, and the map to homomorphisms

* `Vac N`: the vacua of the theory `T^N`; the lower ones `j < N/2` and the upper ones `N - k`,
  `1 ≤ k ≤ N/2`;
* `Path x y`: at most one element (`Path.subsingleton`), the finest chain of vacua from `x` to `y`;
  `lst π` is the list of the sizes of its factors, so that `Lam (lst π)` is the finest term;
* `mul π₁ π₂`: the product of the finest terms, (5.91) of [GMW]: tensor product through a lower
  vacuum, and the contraction `kap : ⋀^(N-2k+1) ⊗ ⋀^(2k) → V` through the upper vacuum `N - k`;
* `phi π`: the map from the finest term to matrices of polynomials;
* `phi_mul`: `phi` takes products to compositions.
-/

universe u

open MvPolynomial Thimbles
open scoped TensorProduct

namespace ThimblesProj

/-- The vacua of `T^N`: lower vacua `j`, `0 ≤ j < N/2`, and upper vacua `N - k`, `1 ≤ k ≤ N/2`. -/
inductive Vac (N : ℕ)
  /-- the lower vacuum `j` -/
  | lo (j : ℕ) (h : 2 * j < N)
  /-- the upper vacuum `N - k` -/
  | up (k : ℕ) (h1 : 1 ≤ k) (h2 : 2 * k ≤ N)

namespace Vac

variable {N : ℕ}

/-- The number of the vacuum, `0, …, N - 1`. -/
def index : Vac N → Fin N
  | lo j h => ⟨j, by omega⟩
  | up k h1 h2 => ⟨N - k, by omega⟩

/-- There is one vacuum for each number `0, …, N - 1`. -/
theorem index_bijective : Function.Bijective (index (N := N)) := by
  constructor
  · rintro (⟨j, h⟩ | ⟨k, h1, h2⟩) (⟨j', h'⟩ | ⟨k', h1', h2'⟩) h3 <;>
      simp only [index, Fin.mk.injEq] at h3
    · subst h3; rfl
    · omega
    · omega
    · obtain rfl : k = k' := by omega
      rfl
  · intro i
    by_cases h : 2 * (i : ℕ) < N
    · exact ⟨lo i h, rfl⟩
    · exact ⟨up (N - i) (by omega) (by omega), Fin.ext (by simp only [index]; omega)⟩

/-- The twist: `E_j = O(j)`, `E_(N-k) = Ω^(N-2k)(N-2k + k)`.  It is also the number of the vacuum
in which the paths from the vacuum go on. -/
def s : Vac N → ℕ
  | lo j _ => j
  | up k _ _ => k

/-- The last lower vacuum of a path that ends in the given vacuum. -/
def e : Vac N → ℕ
  | lo j _ => j
  | up k _ _ => k - 1

/-- `0` for a lower and `1` for an upper vacuum. -/
def g : Vac N → ℕ
  | lo _ _ => 0
  | up _ _ _ => 1

lemma e_add_g (x : Vac N) : x.e + x.g = x.s := by
  cases x with
  | lo j h => rfl
  | up k h1 h2 => exact Nat.sub_add_cancel h1

/-- The degree of the forms: `0` for the lower vacua, `N - 2k` for the upper vacuum `N - k`. -/
def p : Vac N → ℕ
  | lo _ _ => 0
  | up k _ _ => N - 2 * k

/-- The factor `⋀^(2k)` with which a path begins that starts in `N - k`. -/
def ll : Vac N → List ℕ
  | lo _ _ => []
  | up k _ _ => [2 * k]

/-- The factor `⋀^(N-2k+1)` with which a path ends that arrives in `N - k`. -/
def rl : Vac N → List ℕ
  | lo _ _ => []
  | up k _ _ => [1 + (N - 2 * k)]

/-- The size of the last factor. -/
def rh : Vac N → ℕ
  | lo _ _ => 0
  | up k _ _ => 1 + (N - 2 * k)

/-- The last factor as a subspace of the exterior algebra. -/
noncomputable def rb (R : Type u) [CommRing R] : (y : Vac N) → Base R N y.rl y.rh
  | lo _ _ => Base.nil R N
  | up k _ _ => Base.single R N (1 + (N - 2 * k))

/-- The Euler contraction for the upper vacua, the identity for the lower ones. -/
noncomputable def fin (R : Type u) [CommRing R] : Vac N → FEnd R N
  | lo _ _ => LinearMap.id
  | up _ _ _ => euler R N

end Vac

/-- The finest chain of vacua from `x` to `y`, if there is one.

`step x y m`: from `x` through all lower vacua `x.s, …, y.e` to `y`; it has `m` steps between
neighbouring lower vacua.  `one k`: the constant path in the upper vacuum `N - k`. -/
inductive Path {N : ℕ} : Vac N → Vac N → Type
  | step (x y : Vac N) (m : ℕ) (h : x.s + m = y.e) : Path x y
  | one (k : ℕ) (h1 : 1 ≤ k) (h2 : 2 * k ≤ N) : Path (Vac.up k h1 h2) (Vac.up k h1 h2)

namespace Path

variable {N : ℕ}

instance subsingleton (x y : Vac N) : Subsingleton (Path x y) := by
  constructor
  rintro (⟨x, y, m, h⟩ | ⟨k, h1, h2⟩) π
  · rcases π with (⟨_, _, m', h'⟩ | ⟨k, h1, h2⟩)
    · obtain rfl : m = m' := by omega
      rfl
    · simp only [Vac.s, Vac.e] at h
      omega
  · cases π with
    | step _ _ m h =>
      simp only [Vac.s, Vac.e] at h
      omega
    | one => rfl

/-- The sizes of the factors of the finest term: `[2k]` if the path starts in the upper vacuum
`N - k`, then `m` factors `1`, then `[N - 2t + 1]` if it ends in the upper vacuum `N - t`.  The
constant path in an upper vacuum has no factors. -/
def lst : {x y : Vac N} → Path x y → List ℕ
  | _, _, step x y m _ => x.ll ++ (List.replicate m 1 ++ y.rl)
  | _, _, one _ _ _ => []

/-- The composition of paths. -/
def comp : {x y z : Vac N} → Path x y → Path y z → Path x z
  | _, _, _, step x y a h, step _ z c h' =>
    step x z (c + y.g + a) (by have := y.e_add_g; omega)
  | _, _, _, step x _ a h, one _ _ _ => step x _ a h
  | _, _, _, one _ _ _, step _ z c h => step _ z c h
  | _, _, _, one k h1 h2, one _ _ _ => one k h1 h2

/-- The constant path. -/
def refl : (x : Vac N) → Path x x
  | Vac.lo _ _ => step _ _ 0 rfl
  | Vac.up k h1 h2 => one k h1 h2

end Path

variable {R : Type u} [CommRing R] {N : ℕ}

/-! ### The products of the finest terms -/

/-- `kap x y = ∑ vol (x₍₂₎ ∧ y) x₍₁₎`: the contraction `⋀^(1+q) ⊗ ⋀^b → V`, for `q + b = N`. -/
noncomputable def kap (R : Type u) [CommRing R] (N q b : ℕ) :
    ⋀[R]^(1 + q) (Fin N → R) →ₗ[R] ⋀[R]^b (Fin N → R) →ₗ[R] ⋀[R]^1 (Fin N → R) :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun (v : ⋀[R]^1 (Fin N → R)) (c : ⋀[R]^q (Fin N → R)) =>
      ((volMul R N).flip c ∘ₗ (⋀[R]^b (Fin N → R)).subtype).smulRight v)
    (fun v v' c => LinearMap.ext fun y => smul_add _ _ _)
    (fun r v c => LinearMap.ext fun y => smul_comm _ _ _)
    (fun v c c' => LinearMap.ext fun y => by simp [add_smul])
    (fun r v c => LinearMap.ext fun y => by simp [mul_smul])) ∘ₗ
    comul R (Fin N → R) 1 q

/-- `r ↦ (v ↦ r v)`, for `r ∈ Lam [] = R`. -/
noncomputable def sm (l : List ℕ) : LamN R N [] →ₗ[R] LamN R N l →ₗ[R] LamN R N l :=
  LinearMap.lsmul R (LamN R N l) ∘ₗ (nilE R N).toLinearMap

lemma sm_apply (l : List ℕ) (r : LamN R N []) (v : LamN R N l) : sm l r v = nilE R N r • v := rfl

lemma lcons_add {h : ℕ} {l : List ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (f f' : ⋀[R]^h (Fin N → R) →ₗ[R] LamN R N l →ₗ[R] M) :
    lcons (f + f') = lcons f + lcons f' := by
  refine LinearMap.ext fun z => ?_
  induction z using cons_induction with
  | add w w' h h' => rw [map_add, h, h', map_add]
  | tmul x r => simp only [LinearMap.add_apply, lcons_tcons]

lemma lcons_smul {h : ℕ} {l : List ℕ} {M : Type*} [AddCommGroup M] [Module R M] (c : R)
    (f : ⋀[R]^h (Fin N → R) →ₗ[R] LamN R N l →ₗ[R] M) : lcons (c • f) = c • lcons f := by
  refine LinearMap.ext fun z => ?_
  induction z using cons_induction with
  | add w w' h h' => rw [map_add, h, h', map_add]
  | tmul x r => simp only [LinearMap.smul_apply, lcons_tcons]

/-- `y' ⊗ v ↦ (x' ⊗ r ↦ r • kap x' y' ⊗ v)`. -/
noncomputable def con (q b : ℕ) (l : List ℕ) :
    LamN R N (b :: l) →ₗ[R] (LamN R N [1 + q] →ₗ[R] LamN R N (1 :: l)) :=
  lcons (LinearMap.mk₂ R
    (fun (y' : ⋀[R]^b (Fin N → R)) (v : LamN R N l) =>
      lcons ((sm (1 :: l)).flip ∘ₗ tcons.flip v ∘ₗ (kap R N q b).flip y'))
    (fun y y' v => by rw [map_add, LinearMap.comp_add, LinearMap.comp_add, lcons_add])
    (fun t y v => by rw [map_smul, LinearMap.comp_smul, LinearMap.comp_smul, lcons_smul])
    (fun y v v' => by rw [map_add, LinearMap.add_comp, LinearMap.comp_add, lcons_add])
    (fun t y v => by rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, lcons_smul]))

lemma con_tcons (q b : ℕ) (l : List ℕ) (y' : ⋀[R]^b (Fin N → R)) (v : LamN R N l)
    (x' : ⋀[R]^(1 + q) (Fin N → R)) (r : LamN R N []) :
    con q b l (tcons y' v) (tcons x' r) = nilE R N r • tcons (kap R N q b x' y') v := by
  rw [con, lcons_tcons, LinearMap.mk₂_apply, lcons_tcons]
  rfl

/-- `f ↦ id_{V^{⊗a}} ⊗ f`. -/
noncomputable def carry {l l' : List ℕ} {m : ℕ} : (a : ℕ) →
    (LamN R N l →ₗ[R] LamN R N (List.replicate m 1 ++ l')) →ₗ[R]
      (LamN R N (List.replicate a 1 ++ l) →ₗ[R] LamN R N (List.replicate (m + a) 1 ++ l'))
  | 0 => LinearMap.id
  | a + 1 => (LinearMap.lTensorHom (⋀[R]^1 (Fin N → R)) :
      (LamN R N (List.replicate a 1 ++ l) →ₗ[R] LamN R N (List.replicate (m + a) 1 ++ l')) →ₗ[R]
        (⋀[R]^1 (Fin N → R) ⊗[R] LamN R N (List.replicate a 1 ++ l) →ₗ[R]
          ⋀[R]^1 (Fin N → R) ⊗[R] LamN R N (List.replicate (m + a) 1 ++ l'))) ∘ₗ carry a

/-- `f ↦ id ⊗ f`, the identity on the first factor of a path that starts in `x`. -/
noncomputable def under {l l' : List ℕ} : (x : Vac N) →
    (LamN R N l →ₗ[R] LamN R N l') →ₗ[R] (LamN R N (x.ll ++ l) →ₗ[R] LamN R N (x.ll ++ l'))
  | .lo _ _ => LinearMap.id
  | .up k _ _ => (LinearMap.lTensorHom (⋀[R]^(2 * k) (Fin N → R)) :
      (LamN R N l →ₗ[R] LamN R N l') →ₗ[R] (⋀[R]^(2 * k) (Fin N → R) ⊗[R] LamN R N l →ₗ[R]
        ⋀[R]^(2 * k) (Fin N → R) ⊗[R] LamN R N l'))

/-- The product at the vacuum `y`, in the case that the first path has only its last factor.
Lower vacuum: `(r, v) ↦ r v`.  Upper vacuum: `(x', y' ⊗ v) ↦ kap x' y' ⊗ v`. -/
noncomputable def bot {l' : List ℕ} {c : ℕ} : (y : Vac N) →
    LamN R N (y.ll ++ (List.replicate c 1 ++ l')) →ₗ[R]
      (LamN R N y.rl →ₗ[R] LamN R N (List.replicate (c + y.g) 1 ++ l'))
  | .lo _ _ => (sm (List.replicate c 1 ++ l')).flip
  | .up k _ _ => con (N - 2 * k) (2 * k) (List.replicate c 1 ++ l')

/-- **The product of two finest terms**, (5.91) of [GMW].  Through a lower vacuum it is the tensor
product; through an upper vacuum the two adjacent factors are contracted by `kap`; constant paths
act by multiplication with scalars. -/
noncomputable def mul : {x y z : Vac N} → (π₁ : Path x y) → (π₂ : Path y z) →
    LamN R N π₁.lst →ₗ[R] LamN R N π₂.lst →ₗ[R] LamN R N (π₁.comp π₂).lst
  | _, _, _, .step x y a _, .step _ _ _ _ => (under x ∘ₗ carry a ∘ₗ bot y).flip
  | _, _, _, .step x _ a h, .one _ _ _ => (sm (Path.step x _ a h).lst).flip
  | _, _, _, .one _ _ _, .step _ z c h => sm (Path.step _ z c h).lst
  | _, _, _, .one _ _ _, .one _ _ _ => sm []

/-! ### The map to matrices of polynomials -/

/-- `κ ↦ (α ↦ α₀ • κ)`, where `α₀` is the coefficient of `1 ∈ ⋀^0`. -/
noncomputable def pr0 (R : Type u) [CommRing R] (N : ℕ) : Frm R N →ₗ[R] FEnd R N where
  toFun κ := (proj0 R N).smulRight κ
  map_add' _ _ := LinearMap.ext fun _ => smul_add _ _ _
  map_smul' _ _ := LinearMap.ext fun _ => smul_comm _ _ _

lemma pr0_apply (κ α : Frm R N) : pr0 R N κ α = proj0 R N α • κ := rfl

/-- `y ⊗ z ↦ (α ↦ vol (α ∧ y) • E z)`. -/
noncomputable def outUp {l : List ℕ} (b : ℕ) (E : LamN R N l →ₗ[R] Frm R N) :
    LamN R N (b :: l) →ₗ[R] FEnd R N :=
  lcons (LinearMap.mk₂ R (fun (y : ⋀[R]^b (Fin N → R)) z => actT R N ((y : EA R N) ⊗ₜ E z))
    (by intros; simp [TensorProduct.add_tmul])
    (by intros; rw [Submodule.coe_smul, ← TensorProduct.smul_tmul', map_smul])
    (by intros; simp [TensorProduct.tmul_add]) (by intros; simp))

lemma outUp_tcons {l : List ℕ} (b : ℕ) (E : LamN R N l →ₗ[R] Frm R N) (y : ⋀[R]^b (Fin N → R))
    (z : LamN R N l) (α : Frm R N) : outUp b E (tcons y z) α = act R N y α • E z := by
  rw [outUp, lcons_tcons, LinearMap.mk₂_apply, actT_tmul]

/-- `z ↦ (α ↦ α₀ • E z)` for a lower vacuum; `y ⊗ z ↦ (α ↦ vol (α ∧ y) • E z)` for an upper one. -/
noncomputable def outer {l : List ℕ} : (x : Vac N) → (LamN R N l →ₗ[R] Frm R N) →
    (LamN R N (x.ll ++ l) →ₗ[R] FEnd R N)
  | .lo _ _, E => pr0 R N ∘ₗ E
  | .up k _ _, E => outUp (2 * k) E

/-- The map from the finest term to homomorphisms.  With `ev (v₁ ⊗ … ⊗ vₘ) = v₁ ⋯ vₘ` and
`ev (v₁ ⊗ … ⊗ vₘ ⊗ x) = v₁ ⋯ vₘ • x`, followed by the Euler contraction if the target is an upper
vacuum. -/
noncomputable def phi : {x y : Vac N} → (π : Path x y) → LamN R N π.lst →ₗ[R] FEnd R N
  | _, _, .step x y m _ => outer x ((y.fin R).restrictScalars R ∘ₗ ev (y.rb R) m)
  | _, _, .one _ _ _ => LinearMap.toSpanSingleton R (FEnd R N) LinearMap.id ∘ₗ (nilE R N).toLinearMap

/-! ### Products go to compositions -/

lemma lin_kap {q b : ℕ} (x : ⋀[R]^(1 + q) (Fin N → R)) (y : ⋀[R]^b (Fin N → R)) :
    lin R N (kap R N q b x y) = act R N y (euler R N (inc R N x)) := by
  have h1 : ∀ t : ⋀[R]^1 (Fin N → R) ⊗[R] ⋀[R]^q (Fin N → R),
      lin R N (TensorProduct.lift (LinearMap.mk₂ R
        (fun (v : ⋀[R]^1 (Fin N → R)) (c : ⋀[R]^q (Fin N → R)) =>
          ((volMul R N).flip c ∘ₗ (⋀[R]^b (Fin N → R)).subtype).smulRight v)
        (fun v v' c => LinearMap.ext fun y => smul_add _ _ _)
        (fun r v c => LinearMap.ext fun y => smul_comm _ _ _)
        (fun v c c' => LinearMap.ext fun y => by simp [add_smul])
        (fun r v c => LinearMap.ext fun y => by simp [mul_smul])) t y) =
      ∑ i, (X i : Pol R N) * act R N y (inc R N (TensorProduct.lid R (EA R N)
        (TensorProduct.map (pair 1 fun _ => prj R i) (⋀[R]^q (Fin N → R)).subtype t))) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add t t' h h' =>
      simp only [map_add, LinearMap.add_apply, h, h', mul_add, Finset.sum_add_distrib]
    | tmul v c =>
      rw [TensorProduct.lift.tmul]
      simp only [LinearMap.mk₂_apply, LinearMap.smulRight_apply, map_smul, lin_eq_pair,
        LinearMap.comp_apply, LinearMap.flip_apply, volMul_apply, Submodule.subtype_apply,
        TensorProduct.map_tmul, TensorProduct.lid_tmul, inc_apply]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.map_smul_of_tower, act_tmul, smul_comm, mul_smul_comm, mul_smul_comm, mul_one]
  refine (h1 _).trans ?_
  rw [euler_inc, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comul_one_left, map_smul, smul_eq_mul]

lemma comp_outUp {l : List ℕ} (b : ℕ) (E : LamN R N l →ₗ[R] Frm R N) (F : FEnd R N)
    (z : LamN R N (b :: l)) : F ∘ₗ outUp b E z = outUp b (F.restrictScalars R ∘ₗ E) z := by
  induction z using cons_induction with
  | add z z' h h' => rw [map_add, LinearMap.comp_add, h, h', map_add]
  | tmul y z =>
    refine LinearMap.ext fun α => ?_
    rw [LinearMap.comp_apply, outUp_tcons, outUp_tcons, map_smul]
    rfl

/-- A map after `outer E` can be moved inside. -/
lemma comp_outer {l : List ℕ} (x : Vac N) (E : LamN R N l →ₗ[R] Frm R N) (F : FEnd R N)
    (z : LamN R N (x.ll ++ l)) :
    F ∘ₗ outer x E z = outer x (F.restrictScalars R ∘ₗ E) z := by
  cases x with
  | lo j h => exact LinearMap.ext fun α => map_smul F _ _
  | up k h1 h2 => exact comp_outUp (2 * k) E F z

lemma outUp_lTensor {l l' : List ℕ} (b : ℕ) (E : LamN R N l' →ₗ[R] Frm R N)
    (f : LamN R N l →ₗ[R] LamN R N l') (z : ⋀[R]^b (Fin N → R) ⊗[R] LamN R N l) :
    outUp b E (f.lTensor (⋀[R]^b (Fin N → R)) z) = outUp b (E ∘ₗ f) z := by
  induction z using TensorProduct.inductionOn with
  | add z z' h h' =>
    rw [map_add]
    refine (map_add (outUp b E) _ _).trans ?_
    exact (congrArg₂ (· + ·) h h').trans (map_add (outUp b (E ∘ₗ f)) z z').symm
  | tmul y z =>
    exact LinearMap.ext fun α => (outUp_tcons b E y (f z) α).trans (outUp_tcons b (E ∘ₗ f) y z α).symm

/-- `outer` of a map that begins with a change of the later factors. -/
lemma outer_under {l l' : List ℕ} (x : Vac N) (E : LamN R N l' →ₗ[R] Frm R N)
    (f : LamN R N l →ₗ[R] LamN R N l') (z : LamN R N (x.ll ++ l)) :
    outer x E (under x f z) = outer x (E ∘ₗ f) z := by
  cases x with
  | lo j h => rfl
  | up k h1 h2 => exact outUp_lTensor (2 * k) E f z

lemma ev_carry {l l' : List ℕ} {h h' : ℕ} (B : Base R N l h) (B' : Base R N l' h') {m : ℕ}
    (F G : FEnd R N) (f : LamN R N l →ₗ[R] LamN R N (List.replicate m 1 ++ l'))
    (h0 : ∀ u, F (ev B' m (f u)) = G (ev B 0 u)) (a : ℕ) (w : LamN R N (List.replicate a 1 ++ l)) :
    F (ev B' (m + a) (carry a f w)) = G (ev B a w) := by
  induction a with
  | zero => exact h0 w
  | succ a ih =>
    change LamN R N (1 :: (List.replicate a 1 ++ l)) at w
    induction w using cons_induction with
    | add w w' h h' =>
      rw [map_add]
      refine (congrArg F (map_add (ev B' (m + (a + 1))) _ _)).trans ?_
      refine Eq.trans ?_ (congrArg G (map_add (ev B (a + 1)) w w')).symm
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) h h'
    | tmul v w =>
      refine (congrArg F (ev_tcons B' (m + a) v (carry a f w))).trans ?_
      refine Eq.trans ?_ (congrArg G (ev_tcons B a v w)).symm
      rw [map_smul, map_smul, ih]

/-- **Relation (R2)**: `lin (kap x y) = act y (euler x)`, for paths. -/
lemma ev_con {l' : List ℕ} {h' : ℕ} (c q b : ℕ) (B' : Base R N l' h') (F : FEnd R N)
    (v : LamN R N (b :: (List.replicate c 1 ++ l'))) (u : LamN R N [1 + q]) :
    F (ev B' (c + 1) (by exact con q b (List.replicate c 1 ++ l') v u)) =
      outUp b (F.restrictScalars R ∘ₗ ev B' c) v
        (euler R N (inc R N ((Base.single R N (1 + q)).β u))) := by
  induction v using cons_induction with
  | add v v' h h' =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ← h, ← h', ← map_add]
    exact congrArg F (map_add (ev B' (c + 1)) _ _)
  | tmul y v =>
    rw [outUp_tcons]
    induction u using cons_induction with
    | add u u' h h' =>
      simp only [map_add, add_smul]
      rw [← h, ← h', ← map_add]
    | tmul x r =>
      rw [con_tcons]
      refine (congrArg F (map_smul (ev B' (c + 1)) _ _)).trans ?_
      rw [LinearMap.map_smul_of_tower]
      refine (congrArg (fun κ => nilE R N r • F κ) (ev_tcons B' c _ v)).trans ?_
      rw [map_smul, lin_kap, single_β, map_smul, LinearMap.map_smul_of_tower,
        LinearMap.map_smul_of_tower, smul_assoc]
      rfl

lemma proj0_inc (r : R) : proj0 R N (inc R N (algebraMap R _ r)) = r • 1 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, inc_apply, ← eb_empty, ← fb_apply,
    LinearMap.map_smul_of_tower, proj0, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same]

lemma ev_lo {l' : List ℕ} {h' : ℕ} (c : ℕ) (B' : Base R N l' h') (F : FEnd R N)
    (v : LamN R N (List.replicate c 1 ++ l')) (r : R) :
    F (ev B' c (r • v)) = proj0 R N (inc R N (algebraMap R _ r)) • F (ev B' c v) := by
  rw [proj0_inc, map_smul, LinearMap.map_smul_of_tower, smul_assoc, one_smul]

/-- The product at the middle vacuum. -/
lemma ev_bot {l' : List ℕ} {h' c : ℕ} (B' : Base R N l' h') (F : FEnd R N) (y : Vac N)
    (v : LamN R N (y.ll ++ (List.replicate c 1 ++ l'))) (u : LamN R N y.rl) :
    F (ev B' (c + y.g) (bot y v u)) =
      outer y (F.restrictScalars R ∘ₗ ev B' c) v (y.fin R (ev (y.rb R) 0 u)) := by
  cases y with
  | lo j h => exact ev_lo c B' F v (nilE R N u)
  | up k h1 h2 => exact ev_con c _ _ B' F v u

/-- **`phi` takes the products of the finest terms to compositions of maps**, in all cases,
in particular for the contraction through an upper vacuum (relation (R2)). -/
theorem phi_mul {x y z : Vac N} (π₁ : Path x y) (π₂ : Path y z) (u : LamN R N π₁.lst)
    (v : LamN R N π₂.lst) : phi (π₁.comp π₂) (mul π₁ π₂ u v) = phi π₂ v ∘ₗ phi π₁ u := by
  cases π₁ with
  | step x y a h =>
    cases π₂ with
    | step y z c h' =>
      refine Eq.trans ?_ (comp_outer x _ _ u).symm
      refine (outer_under x _ (carry a (bot y v)) u).trans ?_
      refine congrArg (fun E => outer x E u) (LinearMap.ext fun w => ?_)
      exact ev_carry (y.rb R) (z.rb R) (z.fin R) (phi (Path.step y z c h') v ∘ₗ y.fin R) (bot y v)
        (fun u => ev_bot (z.rb R) (z.fin R) y v u) a w
    | one k h1 h2 =>
      refine (map_smul (phi (Path.step x (Vac.up k h1 h2) a h)) (nilE R N v) u).trans ?_
      exact (LinearMap.smul_comp (nilE R N v) LinearMap.id
        (phi (Path.step x (Vac.up k h1 h2) a h) u)).symm
  | one k h1 h2 =>
    cases π₂ with
    | step y z c h' =>
      refine (map_smul (phi (Path.step (Vac.up k h1 h2) z c h')) (nilE R N u) v).trans ?_
      refine LinearMap.ext fun α => ?_
      exact (LinearMap.map_smul_of_tower (phi (Path.step (Vac.up k h1 h2) z c h') v)
        (nilE R N u) α).symm
    | one k h1 h2 =>
      refine LinearMap.ext fun α => ?_
      change (nilE R N u * nilE R N v) • α = nilE R N v • nilE R N u • α
      rw [mul_comm, mul_smul]

end ThimblesProj
