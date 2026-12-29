-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesModel.Detectors
import ThimblesProj.Pairing

/-!
# Contractions with several covectors in the exterior algebra

* `ctr f n`: the contraction with the covectors `f 0, …, f (n-1)`, one after the other.
* `pair_eq_ctr`: the pairing of `⋀^n V` with `f` is `ctr f n`, followed by the constant term.
* `vol_ctr_mul` (integration by parts): `vol (ctr f r X ∧ Y) = ± vol (X ∧ ctr f r Y)`.
* `con_left`, `con_right`: the contraction with the interior amplitude of `T^{SU(N)}` in this language.
-/

universe u

open scoped TensorProduct
open exteriorPower

namespace Thimbles.Model

open ThimblesProj (EA vol prj del)

variable {R : Type u} [CommRing R] {N : ℕ}

/-- The contraction with a covector. -/
noncomputable abbrev ctr₁ (d : Module.Dual R (Fin N → R)) : EA R N →ₗ[R] EA R N :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (Fin N → R))) d

/-- The contraction with `f 0`, then with `f 1`, …, then with `f (n - 1)`. -/
noncomputable def ctr (f : ℕ → Module.Dual R (Fin N → R)) : ℕ → (EA R N →ₗ[R] EA R N)
  | 0 => LinearMap.id
  | n + 1 => ctr₁ (f n) ∘ₗ ctr f n

/-- The constant term. -/
noncomputable def cst : EA R N →ₗ[R] R := (ExteriorAlgebra.algebraMapInv (R := R) (M := Fin N → R)).toLinearMap

lemma ctr_zero (f : ℕ → Module.Dual R (Fin N → R)) (X : EA R N) : ctr f 0 X = X := rfl
lemma ctr_succ (f : ℕ → Module.Dual R (Fin N → R)) (n : ℕ) (X : EA R N) :
    ctr f (n + 1) X = ctr₁ (f n) (ctr f n X) := rfl

lemma ctr_congr {f g : ℕ → Module.Dual R (Fin N → R)} {n : ℕ} (h : ∀ k < n, f k = g k) (X : EA R N) :
    ctr f n X = ctr g n X := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ctr_succ, ctr_succ, ih fun k hk => h k (by omega), h n (by omega)]

lemma ctr_add (f : ℕ → Module.Dual R (Fin N → R)) (a b : ℕ) (X : EA R N) :
    ctr f (a + b) X = ctr (fun k => f (k + a)) b (ctr f a X) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← add_assoc, ctr_succ, ctr_succ, ih, add_comm b a]

/-- The product rule. -/
lemma ctr₁_mul (d : Module.Dual R (Fin N → R)) {n : ℕ} (X : ⋀[R]^n (Fin N → R)) (Y : EA R N) :
    ctr₁ d ((X : EA R N) * Y) = ctr₁ d X * Y + ((-1 : ℤˣ) ^ n) • ((X : EA R N) * ctr₁ d Y) := by
  suffices h : (ctr₁ d ∘ₗ LinearMap.mulRight R Y) ∘ₗ (⋀[R]^n (Fin N → R)).subtype =
      (LinearMap.mulRight R Y ∘ₗ ctr₁ d + ((-1 : ℤˣ) ^ n) • LinearMap.mulRight R (ctr₁ d Y)) ∘ₗ
        (⋀[R]^n (Fin N → R)).subtype from congr($h X)
  apply exteriorPower.linearMap_ext
  ext v
  change ctr₁ d (ExteriorAlgebra.ιMulti R n v * Y) = ctr₁ d (ExteriorAlgebra.ιMulti R n v) * Y +
    ((-1 : ℤˣ) ^ n) • (ExteriorAlgebra.ιMulti R n v * ctr₁ d Y)
  clear X
  induction n with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply, pow_zero, one_smul, one_mul, one_mul]
    rw [show ctr₁ d (1 : EA R N) = 0 from CliffordAlgebra.contractLeft_one _ _, zero_mul, zero_add]
  | succ n ih =>
    have h1 : ∀ (a : Fin N → R) (b : EA R N), ctr₁ d (ExteriorAlgebra.ι R a * b) =
        d a • b - ExteriorAlgebra.ι R a * ctr₁ d b := fun a b => CliffordAlgebra.contractLeft_ι_mul _ _ _
    rw [ExteriorAlgebra.ιMulti_succ_apply, mul_assoc, h1, h1, ih, sub_mul, mul_add, smul_mul_assoc, pow_succ,
      mul_neg_one, Units.neg_smul, mul_smul_comm, mul_assoc, mul_assoc]
    abel

/-- `vol` of a contraction is `0`. -/
lemma vol_ctr₁ (d : Module.Dual R (Fin N → R)) (X : EA R N) : vol R N (ctr₁ d X) = 0 := by
  have h : d = ∑ i, d (Pi.single i 1) • prj R i := by
    refine (Pi.basisFun R (Fin N)).ext fun i => ?_
    simp [Pi.single_apply]
  have h1 : ctr₁ d X = ∑ i, d (Pi.single i 1) • ctr₁ (prj R i) X := by
    conv_lhs => rw [h]
    simp only [ctr₁, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [h1, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, show vol R N (ctr₁ (prj R i) X) = 0 from ThimblesProj.vol_del i X, smul_zero]

lemma ctr₁_mem {n : ℕ} (d : Module.Dual R (Fin N → R)) (X : ⋀[R]^(n + 1) (Fin N → R)) :
    ctr₁ d (X : EA R N) ∈ ⋀[R]^n (Fin N → R) := by
  suffices h : LinearMap.range (ctr₁ d ∘ₗ (⋀[R]^(n + 1) (Fin N → R)).subtype) ≤ ⋀[R]^n (Fin N → R) from
    h ⟨X, rfl⟩
  have h2 : ∀ v, ctr₁ d (ExteriorAlgebra.ιMulti R (n + 1) v) ∈ ⋀[R]^n (Fin N → R) := by
    intro v
    rw [show ctr₁ d (ExteriorAlgebra.ιMulti R (n + 1) v) = _ from ThimblesProj.contract_ιMulti d n v]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (exteriorPower.ιMulti R n _).2
  rintro _ ⟨X, rfl⟩
  have h3 : X ∈ (⊤ : Submodule R (⋀[R]^(n + 1) (Fin N → R))) := trivial
  rw [← exteriorPower.ιMulti_span] at h3
  induction h3 using Submodule.span_induction with
  | mem x hx => obtain ⟨v, rfl⟩ := hx; exact h2 v
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

lemma ctr_mem (f : ℕ → Module.Dual R (Fin N → R)) (n : ℕ) : ∀ {m : ℕ} (X : ⋀[R]^(n + m) (Fin N → R)),
    ctr f n (X : EA R N) ∈ ⋀[R]^m (Fin N → R) := by
  induction n with
  | zero =>
    intro m X
    rw [ctr_zero]
    exact ThimblesProj.mem_congr (zero_add m) X
  | succ n ih =>
    intro m X
    rw [ctr_succ]
    have h := ih (m := m + 1) ⟨(X : EA R N), ThimblesProj.mem_congr (by omega) X⟩
    exact ctr₁_mem (f n) ⟨_, h⟩

/-- Two contractions commute up to a sign. -/
lemma ctr_ctr₁ (f : ℕ → Module.Dual R (Fin N → R)) (n : ℕ) (d : Module.Dual R (Fin N → R)) (X : EA R N) :
    ctr f n (ctr₁ d X) = ((-1 : ℤˣ) ^ n) • ctr₁ d (ctr f n X) := by
  induction n with
  | zero => simp [ctr_zero]
  | succ n ih =>
    rw [ctr_succ, ih, map_zsmul_unit, ctr_succ, pow_succ, mul_neg_one, Units.neg_smul, ← smul_neg]
    exact congrArg _ (CliffordAlgebra.contractLeft_comm _ _ _)

lemma ctr_ctr (f g : ℕ → Module.Dual R (Fin N → R)) (n m : ℕ) (X : EA R N) :
    ctr f n (ctr g m X) = ((-1 : ℤˣ) ^ (n * m)) • ctr g m (ctr f n X) := by
  induction m with
  | zero => simp [ctr_zero]
  | succ m ih => rw [ctr_succ, ctr_ctr₁, ih, map_zsmul_unit, smul_smul, ctr_succ, ← pow_add, mul_add, mul_one, add_comm n]

/-- **Integration by parts.** -/
lemma vol_ctr_mul (f : ℕ → Module.Dual R (Fin N → R)) (r : ℕ) : ∀ {n : ℕ} (X : ⋀[R]^n (Fin N → R)) (Y : EA R N),
    r ≤ n → vol R N (ctr f r (X : EA R N) * Y) =
      ((-1 : ℤˣ) ^ (r * (n + 1))) • vol R N ((X : EA R N) * ctr f r Y) := by
  induction r with
  | zero => intro n X Y _; simp [ctr_zero]
  | succ r ih =>
    intro n X Y hr
    obtain ⟨m, rfl⟩ : ∃ m, n = r + (m + 1) := ⟨n - r - 1, by omega⟩
    have h1 := ctr₁_mul (f r) ⟨_, ctr_mem f r X⟩ Y
    have h2 := congrArg (vol R N) h1
    rw [vol_ctr₁, map_add, map_zsmul_unit] at h2
    have h3 := ih X (ctr₁ (f r) Y) (by omega)
    rw [ctr_succ, eq_neg_of_add_eq_zero_left h2.symm]
    change -((-1 : ℤˣ) ^ (m + 1) • vol R N (ctr f r (X : EA R N) * ctr₁ (f r) Y)) = _
    rw [h3, ctr_ctr₁, mul_smul_comm, map_zsmul_unit, smul_smul, smul_smul, ctr_succ, ← Units.neg_smul]
    congr 1
    rw [← pow_add, ← pow_add, ← neg_one_mul, ← pow_succ']
    congr 1; ring

lemma ctr_succ' (f : ℕ → Module.Dual R (Fin N → R)) (n : ℕ) (X : EA R N) :
    ctr f (n + 1) X = ctr (fun k => f (k + 1)) n (ctr₁ (f 0) X) := by
  rw [add_comm, ctr_add]; rfl

/-- The pairing with covectors is the iterated contraction. -/
lemma pair_eq_ctr (f : ℕ → Module.Dual R (Fin N → R)) (n : ℕ) (X : ⋀[R]^n (Fin N → R)) :
    pair n f X = cst (ctr f n (X : EA R N)) := by
  induction n generalizing f with
  | zero =>
    suffices h : pair 0 f = cst ∘ₗ (⋀[R]^0 (Fin N → R)).subtype from congr($h X)
    apply exteriorPower.linearMap_ext
    ext v
    change pair 0 f (exteriorPower.ιMulti R 0 v) = cst (ExteriorAlgebra.ιMulti R 0 v)
    rw [pair_ιMulti, ExteriorAlgebra.ιMulti_zero_apply]
    simp [cst]
  | succ n ih =>
    rw [ThimblesProj.pair_succ, ih, ctr_succ']
    congr 2
    exact congrArg Subtype.val
      (ExteriorAlgebra.toExteriorPower_coe (R := R) (M := Fin N → R) n ⟨_, ctr₁_mem (f 0) X⟩)

/-- The covectors `f 0, …, f (a - 1), g 0, g 1, …`. -/
def glue (a : ℕ) (f g : ℕ → Module.Dual R (Fin N → R)) (k : ℕ) : Module.Dual R (Fin N → R) :=
  if k < a then f k else g (k - a)

lemma ctr_glue (a b : ℕ) (f g : ℕ → Module.Dual R (Fin N → R)) (X : EA R N) :
    ctr (glue a f g) (a + b) X = ctr g b (ctr f a X) := by
  rw [ctr_add, ctr_congr (f := glue a f g) (g := f) (n := a) fun k hk => ite_eq_left hk]
  refine ctr_congr (fun k _ => ?_) _
  rw [glue, ite_eq_right (by omega), Nat.add_sub_cancel]

/-- Linear forms on `⋀^n V` are combinations of the pairings with covectors. -/
lemma dual_ext {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (φ ψ : (⋀[R]^n (Fin N → R) →ₗ[R] R) →ₗ[R] M) (h : ∀ f, φ (pair n f) = ψ (pair n f)) : φ = ψ := by
  classical
  let B := (Pi.basisFun R (Fin N)).exteriorPower n
  refine B.dualBasis.ext fun S => ?_
  have h1 : B.dualBasis S = pair n (ThimblesProj.sq R (S.1.sort (· ≤ ·))) := by
    refine LinearMap.ext fun y => ?_
    rw [Module.Basis.dualBasis_apply]
    refine Eq.trans ?_ (ThimblesProj.repr_eq_pair y S.2)
    have h2 : B.coord S = (ThimblesProj.eb R N).coord S.1 ∘ₗ (⋀[R]^n (Fin N → R)).subtype := by
      refine B.ext fun S' => ?_
      rw [LinearMap.comp_apply, Submodule.subtype_apply, ThimblesProj.coe_exteriorPower_basis,
        Module.Basis.coord_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
        Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
      congr 1
      exact propext ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
    exact congr($h2 y)
  rw [h1, h]

/-- The linear form `a ⊗ b ↦ φ a * ψ b`. -/
noncomputable def form {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] :
    (A →ₗ[R] R) →ₗ[R] (B →ₗ[R] R) →ₗ[R] A ⊗[R] B →ₗ[R] R :=
  LinearMap.mk₂ R (fun φ ψ => LinearMap.mul' R R ∘ₗ TensorProduct.map φ ψ)
    (fun φ φ' ψ => by ext; simp [add_mul]) (fun c φ ψ => by ext; simp [mul_assoc])
    (fun φ ψ ψ' => by ext; simp [mul_add]) (fun c φ ψ => by ext; simp [mul_left_comm])

lemma form_tmul {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (φ : A →ₗ[R] R)
    (ψ : B →ₗ[R] R) (a : A) (b : B) : form φ ψ (a ⊗ₜ b) = φ a * ψ b := by simp [form]

lemma form_eq {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (φ : A →ₗ[R] R)
    (ψ : B →ₗ[R] R) (w : A ⊗[R] B) : form φ ψ w = LinearMap.mul' R R (TensorProduct.map φ ψ w) := rfl

lemma form_lTensor {A B B' : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup B'] [Module R B'] (φ : A →ₗ[R] R) (ψ : B' →ₗ[R] R) (χ : B →ₗ[R] B') (w : A ⊗[R] B) :
    form φ ψ (χ.lTensor A w) = form φ (ψ ∘ₗ χ) w := by
  induction w using TensorProduct.inductionOn with
  | add y y' h h' => simp only [map_add, h, h']
  | tmul y y' => simp only [LinearMap.lTensor_tmul, form_tmul, LinearMap.comp_apply]

lemma form_rTensor {A A' B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
    [AddCommGroup B] [Module R B] (φ : A' →ₗ[R] R) (ψ : B →ₗ[R] R) (χ : A →ₗ[R] A') (w : A ⊗[R] B) :
    form φ ψ (χ.rTensor B w) = form (φ ∘ₗ χ) ψ w := by
  induction w using TensorProduct.inductionOn with
  | add y y' h h' => simp only [map_add, h, h']
  | tmul y y' => simp only [LinearMap.rTensor_tmul, form_tmul, LinearMap.comp_apply]

lemma form_ext₁ {a : ℕ} {B : Type u} [AddCommGroup B] [Module R B] (L : ⋀[R]^a (Fin N → R) ⊗[R] B)
    (ψ : B →ₗ[R] R) (F : (⋀[R]^a (Fin N → R) →ₗ[R] R) →ₗ[R] R)
    (h : ∀ f, form (pair a f) ψ L = F (pair a f)) (φ : ⋀[R]^a (Fin N → R) →ₗ[R] R) : form φ ψ L = F φ :=
  congr($(dual_ext (LinearMap.applyₗ L ∘ₗ form.flip ψ) F h) φ)

lemma form_ext₂ {b : ℕ} {A : Type u} [AddCommGroup A] [Module R A] (L : A ⊗[R] ⋀[R]^b (Fin N → R))
    (φ : A →ₗ[R] R) (F : (⋀[R]^b (Fin N → R) →ₗ[R] R) →ₗ[R] R)
    (h : ∀ g, form φ (pair b g) L = F (pair b g)) (ψ : ⋀[R]^b (Fin N → R) →ₗ[R] R) : form φ ψ L = F ψ :=
  congr($(dual_ext (LinearMap.applyₗ L ∘ₗ form φ) F h) ψ)

lemma form_separating {ι κ : Type*} {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (B₁ : Module.Basis ι R A) (B₂ : Module.Basis κ R B) {w w' : A ⊗[R] B}
    (h : ∀ φ ψ, form φ ψ w = form φ ψ w') : w = w' := by
  refine (B₁.tensorProduct B₂).ext_elem fun ⟨S₁, S₂⟩ => ?_
  have h3 : ∀ y : A ⊗[R] B, (B₁.tensorProduct B₂).repr y (S₁, S₂) = form (B₁.coord S₁) (B₂.coord S₂) y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add y y' h h' => rw [map_add, map_add, ← h, ← h']; rfl
    | tmul y y' => rw [form_tmul, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]; rfl
  rw [h3, h3, h]

/-- An element of `⋀^a V ⊗ ⋀^b V` is determined by its pairings with covectors. -/
lemma tensor_ext_form {a b : ℕ} {w w' : ⋀[R]^a (Fin N → R) ⊗[R] ⋀[R]^b (Fin N → R)}
    (h : ∀ f g, form (pair a f) (pair b g) w = form (pair a f) (pair b g) w') : w = w' := by
  have h1 : ∀ φ g, form φ (pair b g) w = form φ (pair b g) w' := fun φ g =>
    form_ext₁ w (pair b g) (LinearMap.applyₗ w' ∘ₗ form.flip (pair b g)) (fun f => h f g) φ
  have h2 : ∀ φ ψ, form φ ψ w = form φ ψ w' := fun φ ψ =>
    form_ext₂ w φ (LinearMap.applyₗ w' ∘ₗ form φ) (fun g => h1 φ g) ψ
  exact form_separating ((Pi.basisFun R (Fin N)).exteriorPower a)
    ((Pi.basisFun R (Fin N)).exteriorPower b) h2

end Thimbles.Model
