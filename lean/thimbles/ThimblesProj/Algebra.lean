-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProj.Iso
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The algebra `B` of the thimbles and the algebra of homomorphisms

* `BHom x y`: `B(x, y)`, the cokernel of the splittings into the finest term, `0` if there is no
  path from `x` to `y`;
* `bcomp`: the product, induced by the product `mul` of the finest terms;
* `Thim R N`: the `R`-linear category with objects the vacua and morphisms `B(x, y)`;
* `GrM R N`: graded modules (the graded submodules of `S ⊗ ⋀V`, with shifts of the grading) and the
  homomorphisms of degree `0`;
* `Phi : Thim R N ⥤ GrM R N`, `x ↦ E_x`, is `R`-linear and fully faithful (`Phi_fullyFaithful`).
-/

universe u

open MvPolynomial Thimbles CategoryTheory
open scoped TensorProduct DirectSum

namespace ThimblesProj

variable {R : Type u} [CommRing R] {N : ℕ}

instance (x y : Vac N) : DecidableEq (Path x y) := fun a b => .isTrue (Subsingleton.elim a b)

/-! ### The products on the quotients -/

lemma toHom_mul {x y z : Vac N} (π₁ : Path x y) (π₂ : Path y z) (u : LamN R N π₁.lst)
    (v : LamN R N π₂.lst) (α : Zm R N x.p) :
    (toHom (π₁.comp π₂) (mul π₁ π₂ u v)).1 α = (toHom π₂ v).1 ((toHom π₁ u).1 α) :=
  Subtype.ext (LinearMap.congr_fun (phi_mul π₁ π₂ u v) (α : Frm R N))

/-- The product of the finest terms, with values in the quotient. -/
noncomputable def mulMk {x y z : Vac N} (π₁ : Path x y) (π₂ : Path y z) :
    LamN R N π₁.lst →ₗ[R] LamN R N π₂.lst →ₗ[R] Quo R N (π₁.comp π₂).lst :=
  (mul π₁ π₂).compr₂ (Rel R N (π₁.comp π₂).lst).mkQ

lemma mulMk_left {x y z : Vac N} (π₁ : Path x y) (π₂ : Path y z) {u : LamN R N π₁.lst}
    (hu : u ∈ Rel R N π₁.lst) (v : LamN R N π₂.lst) : mulMk π₁ π₂ u v = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).mpr ((ker_toHom _ _).mp ?_)
  refine Subtype.ext (LinearMap.ext fun α => ?_)
  rw [toHom_mul, (ker_toHom π₁ u).mpr hu]
  exact map_zero (toHom π₂ v).1

lemma mulMk_right {x y z : Vac N} (π₁ : Path x y) (π₂ : Path y z) (u : LamN R N π₁.lst)
    {v : LamN R N π₂.lst} (hv : v ∈ Rel R N π₂.lst) : mulMk π₁ π₂ u v = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).mpr ((ker_toHom _ _).mp ?_)
  refine Subtype.ext (LinearMap.ext fun α => ?_)
  rw [toHom_mul, (ker_toHom π₂ v).mpr hv]
  rfl

/-- The product `B(π₁) ⊗ B(π₂) → B(π₁ π₂)`. -/
noncomputable def mulQ {x y z : Vac N} (π₁ : Path x y) (π₂ : Path y z) :
    Quo R N π₁.lst →ₗ[R] Quo R N π₂.lst →ₗ[R] Quo R N (π₁.comp π₂).lst :=
  (Rel R N π₁.lst).liftQ
    { toFun := fun u => (Rel R N π₂.lst).liftQ (mulMk π₁ π₂ u) fun _ hv =>
        LinearMap.mem_ker.mpr (mulMk_right π₁ π₂ u hv)
      map_add' := fun u u' => Submodule.linearMap_qext _ (LinearMap.ext fun v =>
        LinearMap.congr_fun (map_add (mulMk π₁ π₂) u u') v)
      map_smul' := fun c u => Submodule.linearMap_qext _ (LinearMap.ext fun v =>
        LinearMap.congr_fun (map_smul (mulMk π₁ π₂) c u) v) }
    fun _ hu => LinearMap.mem_ker.mpr (Submodule.linearMap_qext _ (LinearMap.ext fun v =>
      mulMk_left π₁ π₂ hu v))

lemma mulQ_mk {x y z : Vac N} (π₁ : Path x y) (π₂ : Path y z) (u : LamN R N π₁.lst)
    (v : LamN R N π₂.lst) : mulQ π₁ π₂ (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (mul π₁ π₂ u v) := rfl

lemma quoHom_mulQ {x y z : Vac N} (π₁ : Path x y) (π₂ : Path y z) (a : Quo R N π₁.lst)
    (b : Quo R N π₂.lst) (α : Zm R N x.p) :
    (quoHom (π₁.comp π₂) (mulQ π₁ π₂ a b)).1 α = (quoHom π₂ b).1 ((quoHom π₁ a).1 α) := by
  induction a using Submodule.Quotient.induction_on with
  | H u =>
    induction b using Submodule.Quotient.induction_on with
    | H v => exact toHom_mul π₁ π₂ u v α

/-! ### The spaces `B(x, y)` and their products -/

variable (R) in
/-- `B(x, y)`: the direct sum over the paths from `x` to `y` of the cokernel of the splittings into
the finest term.  As there is at most one path, this is one cokernel or `0`. -/
abbrev BHom (x y : Vac N) : Type u := ⨁ π : Path x y, Quo R N π.lst

/-- The product `B(x, y) ⊗ B(y, z) → B(x, z)`, given on the finest terms by `mul`. -/
noncomputable def bcomp (x y z : Vac N) : BHom R x y →ₗ[R] BHom R y z →ₗ[R] BHom R x z :=
  DirectSum.toModule R _ _ fun π₁ => LinearMap.flip (DirectSum.toModule R _ _ fun π₂ =>
    LinearMap.flip ((mulQ π₁ π₂).compr₂ (DirectSum.lof R _ (fun π : Path x z => Quo R N π.lst)
      (π₁.comp π₂))))

lemma bcomp_lof {x y z : Vac N} (π₁ : Path x y) (π₂ : Path y z) (a : Quo R N π₁.lst)
    (b : Quo R N π₂.lst) :
    bcomp x y z (DirectSum.lof R _ (fun π : Path x y => Quo R N π.lst) π₁ a)
      (DirectSum.lof R _ (fun π : Path y z => Quo R N π.lst) π₂ b) =
      DirectSum.lof R _ (fun π : Path x z => Quo R N π.lst) (π₁.comp π₂) (mulQ π₁ π₂ a b) := by
  rw [bcomp, DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof]
  rfl

/-- The unit `1 ∈ Lam [] = R` of the constant path. -/
noncomputable def unitL (R : Type u) [CommRing R] {N : ℕ} : (x : Vac N) → LamN R N (Path.refl x).lst
  | .lo _ _ => (nilE R N).symm 1
  | .up _ _ _ => (nilE R N).symm 1

/-- The unit of `B(x, x)`. -/
noncomputable def bone (x : Vac N) : BHom R x x :=
  DirectSum.lof R _ (fun π : Path x x => Quo R N π.lst) (Path.refl x)
    (Submodule.Quotient.mk (unitL R x))

/-- The map `B(x, y) → Hom(E_x, E_y)`. -/
noncomputable def bPhi (x y : Vac N) : BHom R x y →ₗ[R] Hm R x y :=
  DirectSum.toModule R _ _ fun π => quoHom π

lemma bPhi_lof {x y : Vac N} (π : Path x y) (a : Quo R N π.lst) :
    bPhi x y (DirectSum.lof R _ (fun π : Path x y => Quo R N π.lst) π a) = quoHom π a :=
  DirectSum.toModule_lof _ _ _

/-- **`Φ : B(x, y) → Hom(E_x, E_y)` is an isomorphism**, for all pairs of vacua. -/
theorem bPhi_bijective (x y : Vac N) : Function.Bijective (bPhi (R := R) x y) := by
  rcases isEmpty_or_nonempty (Path x y) with h | ⟨⟨π⟩⟩
  · constructor
    · exact fun a b _ => DFinsupp.ext fun π => (h.false π).elim
    · exact fun φ => ⟨0, by rw [map_zero, hom_eq_zero h φ]⟩
  · have h1 : ∀ a : BHom R x y,
        DirectSum.lof R _ (fun π : Path x y => Quo R N π.lst) π (a π) = a := by
      intro a
      refine DFinsupp.ext fun π' => ?_
      obtain rfl := Subsingleton.elim π π'
      exact DirectSum.lof_apply _ _ _
    constructor
    · intro a b hab
      rw [← h1 a, ← h1 b, bPhi_lof, bPhi_lof] at hab
      rw [← h1 a, ← h1 b, (quoHom_bijective π).1 hab]
    · intro φ
      obtain ⟨a, rfl⟩ := (quoHom_bijective π).2 φ
      exact ⟨_, bPhi_lof π a⟩

theorem bPhi_bcomp {x y z : Vac N} (a : BHom R x y) (b : BHom R y z) (α : Zm R N x.p) :
    (bPhi x z (bcomp x y z a b)).1 α = (bPhi y z b).1 ((bPhi x y a).1 α) := by
  induction a using DirectSum.induction_on with
  | zero =>
    rw [map_zero, LinearMap.zero_apply, map_zero, map_zero]
    exact (map_zero (bPhi y z b).1).symm
  | add a a' h h' =>
    rw [map_add, LinearMap.add_apply, map_add, map_add]
    refine (congrArg₂ (· + ·) h h').trans ?_
    exact (map_add (bPhi y z b).1 _ _).symm
  | of π₁ a =>
    induction b using DirectSum.induction_on with
    | zero =>
      rw [map_zero, map_zero, map_zero]
      rfl
    | add b b' h h' =>
      rw [map_add, map_add, map_add]
      exact congrArg₂ (· + ·) h h'
    | of π₂ b =>
      refine (congrArg (fun c => (bPhi x z c).1 α) (bcomp_lof π₁ π₂ a b)).trans ?_
      rw [bPhi_lof, quoHom_mulQ]
      exact congrArg₂ (fun (φ : Hm R y z) (ψ : Hm R x y) => φ.1 (ψ.1 α)) (bPhi_lof π₂ b).symm
        (bPhi_lof π₁ a).symm

theorem bPhi_bone (x : Vac N) (α : Zm R N x.p) : (bPhi x x (bone x)).1 α = α := by
  rw [bone, bPhi_lof, quoHom_mk]
  refine Subtype.ext ?_
  rw [toHom_apply]
  cases x with
  | lo j h =>
    change proj0 R N α • inc R N (algebraMap R _ (nilE R N ((nilE R N).symm 1))) = α
    rw [LinearEquiv.apply_symm_apply, map_one, inc_apply, ← eb_empty, ← fb_apply]
    exact proj0_smul_one α.2.1
  | up k h1 h2 =>
    change nilE R N ((nilE R N).symm 1) • (α : Frm R N) = α
    rw [LinearEquiv.apply_symm_apply, one_smul]

/-! ### The two categories -/

lemma bcomp_add_left {x y z : Vac N} (a a' : BHom R x y) (b : BHom R y z) :
    bcomp x y z (a + a') b = bcomp x y z a b + bcomp x y z a' b := by
  rw [map_add, LinearMap.add_apply]

lemma bcomp_add_right {x y z : Vac N} (a : BHom R x y) (b b' : BHom R y z) :
    bcomp x y z a (b + b') = bcomp x y z a b + bcomp x y z a b' := by
  rw [map_add]

lemma bcomp_smul_left {x y z : Vac N} (c : R) (a : BHom R x y) (b : BHom R y z) :
    bcomp x y z (c • a) b = c • bcomp x y z a b := by
  rw [map_smul, LinearMap.smul_apply]

lemma bcomp_smul_right {x y z : Vac N} (c : R) (a : BHom R x y) (b : BHom R y z) :
    bcomp x y z a (c • b) = c • bcomp x y z a b := by
  rw [map_smul]

/-- The category of the thimbles: its objects are the vacua. -/
structure Thim (R : Type u) [CommRing R] (N : ℕ) where
  /-- the vacuum -/
  vac : Vac N

noncomputable instance : Category.{u} (Thim R N) where
  Hom x y := BHom R x.vac y.vac
  id x := bone x.vac
  comp f g := bcomp _ _ _ f g
  id_comp f := (bPhi_bijective _ _).1 (Subtype.ext (LinearMap.ext fun α => by
    rw [bPhi_bcomp, bPhi_bone]))
  comp_id f := (bPhi_bijective _ _).1 (Subtype.ext (LinearMap.ext fun α => by
    rw [bPhi_bcomp, bPhi_bone]))
  assoc f g h := (bPhi_bijective _ _).1 (Subtype.ext (LinearMap.ext fun α => by
    rw [bPhi_bcomp, bPhi_bcomp, bPhi_bcomp, bPhi_bcomp]))

noncomputable instance : Preadditive (Thim R N) where
  homGroup x y := inferInstanceAs (AddCommGroup (BHom R x.vac y.vac))
  add_comp _ _ _ f f' g := bcomp_add_left f f' g
  comp_add _ _ _ f g g' := bcomp_add_right f g g'

noncomputable instance : Linear R (Thim R N) where
  homModule x y := inferInstanceAs (Module R (BHom R x.vac y.vac))
  smul_comp _ _ _ c f g := bcomp_smul_left c f g
  comp_smul _ _ _ f c g := bcomp_smul_right c f g

/-- Graded `S`-modules: the graded submodules `M` of `S ⊗ ⋀V`, with the grading shifted by `d`; the
part of degree `n` is the set of forms in `M` with coefficients of degree `n + d`. -/
structure GrM (R : Type u) [CommRing R] (N : ℕ) where
  /-- the module -/
  M : Submodule (Pol R N) (Frm R N)
  /-- the shift of the grading -/
  d : ℤ
  /-- the module contains the homogeneous parts of its elements -/
  homog : ∀ (m : ℕ), ∀ α ∈ M, hc R N m α ∈ M

noncomputable instance : Category.{u} (GrM R N) where
  Hom x y := GHom x.M x.d y.M y.d
  id x := ⟨LinearMap.id, fun _ _ h => h⟩
  comp f g := ⟨g.1 ∘ₗ f.1, fun n α hα => g.2 n _ (f.2 n α hα)⟩

noncomputable instance : Preadditive (GrM R N) where
  homGroup x y := inferInstanceAs (AddCommGroup (GHom x.M x.d y.M y.d))
  add_comp _ _ _ f f' g := Subtype.ext (LinearMap.ext fun α => map_add g.1 (f.1 α) (f'.1 α))
  comp_add _ _ _ _ _ _ := rfl

noncomputable instance : Linear R (GrM R N) where
  homModule x y := inferInstanceAs (Module R (GHom x.M x.d y.M y.d))
  smul_comp _ _ _ c f g := Subtype.ext (LinearMap.ext fun α =>
    LinearMap.map_smul_of_tower g.1 c (f.1 α))
  comp_smul _ _ _ _ _ _ := rfl

/-- The graded module of `Ω^p(p + d)`: the kernel of the Euler contraction on `S(d) ⊗ ⋀^p V`.
For `p = 0` it is `S(d)`. -/
noncomputable def Zo (R : Type u) [CommRing R] (N p : ℕ) (d : ℤ) : GrM R N where
  M := Zm R N p
  d := d
  homog m α h := ⟨hc_mem_frmExt m h.1, LinearMap.mem_ker.mpr (by
    rw [euler_hc, LinearMap.mem_ker.mp h.2, map_zero])⟩

/-- `E_j = S(j)`, `E_(N-k) = Ω^(N-2k)(N-k)` as graded modules. -/
noncomputable def E (R : Type u) [CommRing R] {N : ℕ} (x : Vac N) : GrM R N := Zo R N x.p x.s

/-- **The functor `Φ`** from the category of the thimbles to the graded modules. -/
noncomputable def Phi (R : Type u) [CommRing R] (N : ℕ) : Thim R N ⥤ GrM R N where
  obj x := E R x.vac
  map f := bPhi _ _ f
  map_id x := Subtype.ext (LinearMap.ext fun α => bPhi_bone x.vac α)
  map_comp f g := Subtype.ext (LinearMap.ext fun α => bPhi_bcomp f g α)

instance : (Phi R N).Additive where
  map_add {_ _ f g} := map_add (bPhi _ _) f g

instance : (Phi R N).Linear R where
  map_smul f c := map_smul (bPhi _ _) c f

/-- **Theorem 2, first part, for graded modules**: `Φ` is fully faithful, that is,
`B(x, y) = Hom(E_x, E_y)` for all pairs of vacua, compatible with products and units. -/
noncomputable def Phi_fullyFaithful (R : Type u) [CommRing R] (N : ℕ) :
    (Phi R N).FullyFaithful where
  preimage φ := (LinearEquiv.ofBijective (bPhi _ _) (bPhi_bijective _ _)).symm φ
  map_preimage φ := (LinearEquiv.ofBijective (bPhi _ _) (bPhi_bijective _ _)).apply_symm_apply φ
  preimage_map f := (LinearEquiv.ofBijective (bPhi _ _) (bPhi_bijective _ _)).symm_apply_apply f

/-! ### The algebras -/

section total

variable {C D ι : Type*} [Category C] [Category D] [Fintype ι] [DecidableEq ι]

/-- The algebra `⨁_{i, j} Hom(X_i, X_j)` of a finite family of objects of a linear category.  The
product of `f : X_i → X_j` and `g : X_j → X_k` is the composition `X_i → X_j → X_k` (first `f`, then
`g`); products of morphisms that do not fit are `0`. -/
def Tot (X : ι → C) : Type _ := ∀ i j : ι, X i ⟶ X j

namespace Tot

omit [Fintype ι] [DecidableEq ι] in
@[ext]
lemma ext {X : ι → C} {f g : Tot X} (h : ∀ i j, f i j = g i j) : f = g :=
  funext fun i => funext fun j => h i j

variable [Preadditive C] [Preadditive D]

instance (X : ι → C) : AddCommGroup (Tot X) :=
  inferInstanceAs (AddCommGroup (∀ i j : ι, X i ⟶ X j))

omit [Fintype ι] [DecidableEq ι] in
lemma add_apply {X : ι → C} (f g : Tot X) (i j : ι) : (f + g) i j = f i j + g i j := rfl

omit [Fintype ι] [DecidableEq ι] in
lemma zero_apply {X : ι → C} (i j : ι) : (0 : Tot X) i j = 0 := rfl

instance [Linear R C] (X : ι → C) : Module R (Tot X) :=
  inferInstanceAs (Module R (∀ i j : ι, X i ⟶ X j))

omit [Fintype ι] [DecidableEq ι] in
lemma smul_apply [Linear R C] {X : ι → C} (c : R) (f : Tot X) (i j : ι) :
    (c • f) i j = c • f i j := rfl

instance (X : ι → C) : Mul (Tot X) := ⟨fun f g i k => ∑ j, f i j ≫ g j k⟩

omit [DecidableEq ι] in
lemma mul_apply {X : ι → C} (f g : Tot X) (i k : ι) : (f * g) i k = ∑ j, f i j ≫ g j k := rfl

instance (X : ι → C) : One (Tot X) :=
  ⟨fun i j => if h : i = j then eqToHom (congrArg X h) else 0⟩

omit [Fintype ι] in
lemma one_apply {X : ι → C} (i j : ι) :
    (1 : Tot X) i j = if h : i = j then eqToHom (congrArg X h) else 0 := rfl

instance (X : ι → C) : Ring (Tot X) :=
  { (inferInstance : AddCommGroup (Tot X)), (inferInstance : Mul (Tot X)),
    (inferInstance : One (Tot X)) with
    left_distrib := fun f g h => ext fun i k => by
      simp only [mul_apply, add_apply, Preadditive.comp_add, Finset.sum_add_distrib]
    right_distrib := fun f g h => ext fun i k => by
      simp only [mul_apply, add_apply, Preadditive.add_comp, Finset.sum_add_distrib]
    zero_mul := fun f => ext fun i k => by
      simp only [mul_apply, zero_apply, Limits.zero_comp, Finset.sum_const_zero]
    mul_zero := fun f => ext fun i k => by
      simp only [mul_apply, zero_apply, Limits.comp_zero, Finset.sum_const_zero]
    mul_assoc := fun f g h => ext fun i k => by
      simp only [mul_apply, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      exact Finset.sum_comm
    one_mul := fun f => ext fun i k => by
      rw [mul_apply, Finset.sum_eq_single i]
      · simp [one_apply]
      · intro j _ hj
        rw [one_apply, dite_eq_right hj.symm, Limits.zero_comp]
      · simp
    mul_one := fun f => ext fun i k => by
      rw [mul_apply, Finset.sum_eq_single k]
      · simp [one_apply]
      · intro j _ hj
        rw [one_apply, dite_eq_right hj, Limits.comp_zero]
      · simp }

variable (R) [Linear R C] [Linear R D]

instance (X : ι → C) : Algebra R (Tot X) := Algebra.ofModule
  (fun c f g => ext fun i k => by
    simp only [mul_apply, smul_apply, Linear.smul_comp, Finset.smul_sum])
  (fun c f g => ext fun i k => by
    simp only [mul_apply, smul_apply, Linear.comp_smul, Finset.smul_sum])

/-- A fully faithful linear functor gives an isomorphism of algebras. -/
noncomputable def mapEquiv (F : C ⥤ D) [F.Additive] [F.Linear R] (hF : F.FullyFaithful)
    (X : ι → C) : Tot X ≃ₐ[R] Tot fun i => F.obj (X i) :=
  AlgEquiv.ofLinearEquiv
    { toFun := fun f i j => F.map (f i j)
      invFun := fun f i j => hF.preimage (f i j)
      left_inv := fun f => ext fun i j => hF.preimage_map _
      right_inv := fun f => ext fun i j => hF.map_preimage _
      map_add' := fun f g => ext fun i j => F.map_add
      map_smul' := fun c f => ext fun i j => F.map_smul _ _ }
    (fun f g => ext fun i k => by
      change F.map ((f * g) i k) = _
      rw [mul_apply, mul_apply, F.map_sum]
      simp only [F.map_comp]
      rfl)

lemma mapEquiv_apply (F : C ⥤ D) [F.Additive] [F.Linear R] (hF : F.FullyFaithful)
    (X : ι → C) (f : Tot X) (i j : ι) : mapEquiv R F hF X f i j = F.map (f i j) := rfl

end Tot

end total

noncomputable instance : Fintype (Vac N) :=
  Fintype.ofBijective (Equiv.ofBijective _ (Vac.index_bijective (N := N))).symm (Equiv.bijective _)

noncomputable instance : DecidableEq (Vac N) := Classical.decEq _

/-- **The algebra `B` of the thimbles**, `⨁_{x, y} B(x, y)`. -/
abbrev BAlg (R : Type u) [CommRing R] (N : ℕ) : Type _ := Tot fun x : Vac N => Thim.mk (R := R) x

/-- The algebra `⨁_{x, y} Hom(E_x, E_y)` of the homomorphisms of degree `0` of graded modules. -/
abbrev HomAlg (R : Type u) [CommRing R] (N : ℕ) : Type _ := Tot fun x : Vac N => E R x

/-- **Theorem 2, first part, for graded modules**: `B ≅ ⨁ Hom(E_x, E_y)` as algebras. -/
noncomputable def algEquiv (R : Type u) [CommRing R] (N : ℕ) : BAlg R N ≃ₐ[R] HomAlg R N :=
  Tot.mapEquiv R (Phi R N) (Phi_fullyFaithful R N) _

end ThimblesProj
