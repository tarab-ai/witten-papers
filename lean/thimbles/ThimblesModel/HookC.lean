-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesModel.Hook

/-!
# The hook with the long column at the end

* `comul_swap`: the comultiplication is graded cocommutative.
* `ribbonHook'`: the ribbon module with columns `1, …, 1, h` (`n` ones) is also the hook with column
  `h` and row `n + 1`.
-/

universe u

open exteriorPower
open scoped TensorProduct

namespace Thimbles.Model

section
variable {R : Type u} [CommRing R] {V : Type u} [AddCommGroup V] [Module R V]

/-- Exterior powers with equal exponents. -/
noncomputable def powCast {n n' : ℕ} (h : n = n') : ⋀[R]^n V ≃ₗ[R] ⋀[R]^n' V :=
  h ▸ LinearEquiv.refl R (⋀[R]^n V)

lemma pairingDual_cast {n n' : ℕ} (hn : n = n') (u : ℤˣ) (y : ⋀[R]^n (Module.Dual R V))
    (y' : ⋀[R]^n' (Module.Dual R V))
    (h : (y : ExteriorAlgebra R (Module.Dual R V)) = u • (y' : ExteriorAlgebra R (Module.Dual R V)))
    (x : ⋀[R]^n V) : pairingDual R V n y x = u • pairingDual R V n' y' (powCast hn x) := by
  subst hn
  have h1 : y = u • y' := Subtype.ext h
  rw [h1, map_zsmul_unit]
  rfl

/-- The pairing with two blocks of covectors in the other order. -/
lemma pair_swap (a b : ℕ) (f f' : ℕ → Module.Dual R V) (h1 : ∀ i < a, f' i = f (i + b))
    (h2 : ∀ i < b, f' (i + a) = f i) (x : ⋀[R]^(a + b) V) :
    pair (a + b) f' x = ((-1 : ℤˣ) ^ (b * a)) • pair (b + a) f (powCast (add_comm a b) x) := by
  refine pairingDual_cast (add_comm a b) _ _ _ ?_ x
  rw [ιMulti_apply_coe, ιMulti_apply_coe]
  have e1 : (fun i : Fin (a + b) => f' i) =
      Fin.append (fun i : Fin a => f (i + b)) (fun i : Fin b => f i) := by
    ext1 i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.val_castAdd, h1 i i.2]
    · rw [Fin.append_right, Fin.val_natAdd, add_comm a, h2 i i.2]
  have e2 : (fun i : Fin (b + a) => f i) =
      Fin.append (fun i : Fin b => f i) (fun i : Fin a => f (i + b)) := by
    ext1 i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.val_castAdd]
    · rw [Fin.append_right, Fin.val_natAdd, add_comm b]
  rw [e1, e2, ← ExteriorAlgebra.ιMulti_mul_ιMulti, ← ExteriorAlgebra.ιMulti_mul_ιMulti]
  exact ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm R _ _

variable {N : ℕ}

/-- An element of `⋀^a V ⊗ ⋀^b V` is determined by its pairings. -/
lemma tensor_ext {a b : ℕ} {y y' : ⋀[R]^a (Fin N → R) ⊗[R] ⋀[R]^b (Fin N → R)}
    (h : ∀ f : ℕ → Module.Dual R (Fin N → R),
      LinearMap.mul' R R (TensorProduct.map (pair a f) (pair b fun i => f (i + a)) y) =
      LinearMap.mul' R R (TensorProduct.map (pair a f) (pair b fun i => f (i + a)) y')) : y = y' := by
  set B := ((Pi.basisFun R (Fin N)).exteriorPower a).tensorProduct
    ((Pi.basisFun R (Fin N)).exteriorPower b) with hB
  refine B.ext_elem fun S => ?_
  obtain ⟨S₁, S₂⟩ := S
  let f : ℕ → Module.Dual R (Fin N → R) := fun i =>
    if h : i < a then covec N R (Set.powersetCard.ofFinEmbEquiv.symm S₁ ⟨i, h⟩)
    else if h : i - a < b then covec N R (Set.powersetCard.ofFinEmbEquiv.symm S₂ ⟨i - a, h⟩) else 0
  have key : ∀ y : ⋀[R]^a (Fin N → R) ⊗[R] ⋀[R]^b (Fin N → R), B.repr y (S₁, S₂) =
      LinearMap.mul' R R (TensorProduct.map (pair a f) (pair b fun i => f (i + a)) y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add y y' h h' => simp only [map_add, h, h', add_apply]
    | tmul y y' =>
      rw [TensorProduct.map_tmul, LinearMap.mul'_apply, hB,
        Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm]
      congr 1
      · exact repr_eq_pair y S₁ _ fun i => by simp [f]
      · exact repr_eq_pair y' S₂ _ fun i => by simp [f]
  rw [key, key, h f]

/-- **The comultiplication is graded cocommutative.** -/
theorem comul_swap (a b : ℕ) (x : ⋀[R]^(a + b) (Fin N → R)) :
    TensorProduct.comm R _ _ (comul R (Fin N → R) a b x) =
      ((-1 : ℤˣ) ^ (b * a)) • comul R (Fin N → R) b a (powCast (add_comm a b) x) := by
  refine tensor_ext fun f => ?_
  rw [map_zsmul_unit, map_zsmul_unit, pair_comul]
  have h1 : ∀ z : ⋀[R]^a (Fin N → R) ⊗[R] ⋀[R]^b (Fin N → R),
      LinearMap.mul' R R (TensorProduct.map (pair b f) (pair a fun i => f (i + b))
        (TensorProduct.comm R _ _ z)) =
      LinearMap.mul' R R (TensorProduct.map (pair a fun i => f (i + b)) (pair b f) z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add z z' h h' => simp only [map_add, h, h']
    | tmul z z' => simp [mul_comm]
  let f' : ℕ → Module.Dual R (Fin N → R) := fun i => if i < a then f (i + b) else f (i - a)
  have h2 : pair a (fun i => f (i + b)) = pair a f' := by
    unfold pair
    congr 2
    ext1 i
    simp [f']
  have h3 : pair b f = pair b fun i => f' (i + a) := by
    unfold pair
    congr 2
    ext1 i
    simp [f']
  rw [h1, h2]
  conv_lhs => rw [h3]
  rw [pair_comul]
  exact pair_swap a b f f' (fun i hi => by simp [f', hi]) (fun i hi => by simp [f']) x

/-! ### The projection -/

section
variable (R) (V)

/-- The action of `⋀¹ V = V` on the factor `Symⁿ`. -/
noncomputable def actSym (h n : ℕ) :
    ⋀[R]^1 V ⊗[R] (⋀[R]^h V ⊗[R] SymPow R V n) →ₗ[R] ⋀[R]^h V ⊗[R] SymPow R V (n + 1) :=
  (mulSym R V n).lTensor (⋀[R]^h V) ∘ₗ
    (TensorProduct.leftComm R (⋀[R]^1 V) (⋀[R]^h V) (SymPow R V n)).toLinearMap

variable {R V} in
lemma actSym_tmul (h n : ℕ) (v : ⋀[R]^1 V) (x : ⋀[R]^h V) (s : SymPow R V n) :
    actSym R V h n (v ⊗ₜ (x ⊗ₜ s)) = x ⊗ₜ mulSym R V n (v ⊗ₜ s) := rfl

lemma actSym_surjective (h n : ℕ) : Function.Surjective (actSym R V h n) :=
  (LinearMap.lTensor_surjective _ (mulSym_surjective n)).comp (LinearEquiv.surjective _)

/-- `Lam (1ⁿ, h) → ⋀^h V ⊗ Symⁿ V`, `v₁ ⊗ … ⊗ vₙ ⊗ x ↦ x ⊗ v₁ ⋯ vₙ`. -/
noncomputable def projC (h : ℕ) : (n : ℕ) → (Lam R V (List.replicate n 1 ++ [h]) →ₗ[R] HookTop R V h n)
  | 0 => ((mulOnes R V 0).lTensor (⋀[R]^h V) :
      ⋀[R]^h V ⊗[R] Lam R V [] →ₗ[R] ⋀[R]^h V ⊗[R] SymPow R V 0)
  | n + 1 => (actSym R V h n ∘ₗ (projC h n).lTensor (⋀[R]^1 V) :
      ⋀[R]^1 V ⊗[R] Lam R V (List.replicate n 1 ++ [h]) →ₗ[R] ⋀[R]^h V ⊗[R] SymPow R V (n + 1))

lemma projC_surjective (h n : ℕ) : Function.Surjective (projC R V h n) := by
  induction n with
  | zero => exact LinearMap.lTensor_surjective _ (mulOnes_surjective 0)
  | succ n ih => exact (actSym_surjective R V h n).comp (LinearMap.lTensor_surjective _ ih)

/-- `(y, z) ↦ y ⊗ z` for lists of exponents. -/
noncomputable def join (s : List ℕ) : (l : List ℕ) → (Lam R V l ⊗[R] Lam R V s →ₗ[R] Lam R V (l ++ s))
  | [] => ((TensorProduct.lid R (Lam R V s)).toLinearMap :
      R ⊗[R] Lam R V s →ₗ[R] Lam R V s)
  | a :: l => ((join s l).lTensor (⋀[R]^a V) ∘ₗ
      (TensorProduct.assoc R (⋀[R]^a V) (Lam R V l) (Lam R V s)).toLinearMap :
      (⋀[R]^a V ⊗[R] Lam R V l) ⊗[R] Lam R V s →ₗ[R] ⋀[R]^a V ⊗[R] Lam R V (l ++ s))

lemma join_surjective (s l : List ℕ) : Function.Surjective (join R V s l) := by
  induction l with
  | nil => exact LinearEquiv.surjective _
  | cons a l ih => exact (LinearMap.lTensor_surjective _ ih).comp (LinearEquiv.surjective _)

/-- A cut of `l` as a cut of `l ++ s`. -/
def cutAppend (s : List ℕ) : {l l' : List ℕ} → Cut l l' → Cut (l ++ s) (l' ++ s)
  | _, _, .here a b t => .here a b (t ++ s)
  | _, _, .there h c => .there h (cutAppend s c)

variable {R V} in
lemma join_cut (s : List ℕ) {l l' : List ℕ} (c : Cut l l') (y : Lam R V l) (z : Lam R V s) :
    join R V s l' (c.map R V y ⊗ₜ z) = (cutAppend s c).map R V (join R V s l (y ⊗ₜ z)) := by
  induction c with
  | here a b t =>
    let F : Lam R V ((a + b) :: t) →ₗ[R] Lam R V (a :: b :: t ++ s) :=
      (join R V s (a :: b :: t) ∘ₗ (TensorProduct.mk R (Lam R V (a :: b :: t)) (Lam R V s)).flip z) ∘ₗ
        (Cut.here a b t).map R V
    let G : Lam R V ((a + b) :: t) →ₗ[R] Lam R V (a :: b :: t ++ s) :=
      (cutAppend s (Cut.here a b t)).map R V ∘ₗ
        (join R V s ((a + b) :: t) ∘ₗ
          (TensorProduct.mk R (Lam R V ((a + b) :: t)) (Lam R V s)).flip z)
    suffices key : F = G from congr($key y)
    refine TensorProduct.ext' (M := ⋀[R]^(a + b) V) (N := Lam R V t) (g := F) (h := G)
      fun x y => ?_
    let P : ⋀[R]^a V ⊗[R] ⋀[R]^b V →ₗ[R] Lam R V (a :: b :: t ++ s) :=
      (join R V s (a :: b :: t) ∘ₗ (TensorProduct.mk R (Lam R V (a :: b :: t)) (Lam R V s)).flip z) ∘ₗ
        ((TensorProduct.assoc R (⋀[R]^a V) (⋀[R]^b V) (Lam R V t)).toLinearMap ∘ₗ
          (TensorProduct.mk R (⋀[R]^a V ⊗[R] ⋀[R]^b V) (Lam R V t)).flip y :
          ⋀[R]^a V ⊗[R] ⋀[R]^b V →ₗ[R] ⋀[R]^a V ⊗[R] (⋀[R]^b V ⊗[R] Lam R V t))
    let Q : ⋀[R]^a V ⊗[R] ⋀[R]^b V →ₗ[R] Lam R V (a :: b :: t ++ s) :=
      ((TensorProduct.assoc R (⋀[R]^a V) (⋀[R]^b V) (Lam R V (t ++ s))).toLinearMap ∘ₗ
          (TensorProduct.mk R (⋀[R]^a V ⊗[R] ⋀[R]^b V) (Lam R V (t ++ s))).flip
            (join R V s t (y ⊗ₜ z)) :
          ⋀[R]^a V ⊗[R] ⋀[R]^b V →ₗ[R] ⋀[R]^a V ⊗[R] (⋀[R]^b V ⊗[R] Lam R V (t ++ s)))
    have h1 : P = Q := TensorProduct.ext' fun w w' => rfl
    exact congr($h1 (comul R V a b x))
  | there a c ih =>
    rename_i l l'
    let F : Lam R V (a :: l) →ₗ[R] Lam R V (a :: l' ++ s) :=
      (join R V s (a :: l') ∘ₗ (TensorProduct.mk R (Lam R V (a :: l')) (Lam R V s)).flip z) ∘ₗ
        (Cut.there a c).map R V
    let G : Lam R V (a :: l) →ₗ[R] Lam R V (a :: l' ++ s) :=
      (cutAppend s (Cut.there a c)).map R V ∘ₗ
        (join R V s (a :: l) ∘ₗ (TensorProduct.mk R (Lam R V (a :: l)) (Lam R V s)).flip z)
    suffices key : F = G from congr($key y)
    refine TensorProduct.ext' (M := ⋀[R]^a V) (N := Lam R V l) (g := F) (h := G) fun x y => ?_
    exact congrArg (fun w => (x ⊗ₜ[R] w : ⋀[R]^a V ⊗[R] Lam R V (l' ++ s))) (ih y)

/-- The relations between the first factors are relations. -/
lemma join_ribbonRel (s l : List ℕ) :
    (tensorL (Lam R V s) (ribbonRel R V l)).map (join R V s l) ≤ ribbonRel R V (l ++ s) := by
  rw [Submodule.map_le_iff_le_comap, tensorL, Submodule.map₂_le]
  intro y hy z _
  change join R V s l (y ⊗ₜ z) ∈ ribbonRel R V (l ++ s)
  induction hy using Submodule.iSup_induction' with
  | mem l' y hy =>
    induction hy using Submodule.iSup_induction' with
    | mem c y hy =>
      obtain ⟨x, rfl⟩ := hy
      rw [join_cut]
      exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (cutAppend s c) ⟨_, rfl⟩)
    | zero => rw [TensorProduct.zero_tmul, map_zero]; exact zero_mem _
    | add y y' _ _ h h' => rw [TensorProduct.add_tmul, map_add]; exact add_mem h h'
  | zero => rw [TensorProduct.zero_tmul, map_zero]; exact zero_mem _
  | add y y' _ _ h h' => rw [TensorProduct.add_tmul, map_add]; exact add_mem h h'

variable {R V} in
lemma projC_join (h n : ℕ) (y : Lam R V (List.replicate n 1)) (x : ⋀[R]^h V) (r : R) :
    projC R V h n (join R V [h] (List.replicate n 1)
      (y ⊗ₜ (x ⊗ₜ[R] r : ⋀[R]^h V ⊗[R] Lam R V []))) =
      ((r • x) ⊗ₜ[R] mulOnes R V n y : ⋀[R]^h V ⊗[R] SymPow R V n) := by
  induction n with
  | zero =>
    suffices key : ∀ y : R, (x ⊗ₜ[R] mulOnes R V 0 (y * r : R) : ⋀[R]^h V ⊗[R] SymPow R V 0) =
        ((r • x) ⊗ₜ[R] mulOnes R V 0 y : ⋀[R]^h V ⊗[R] SymPow R V 0) by
      have h2 : ∀ y : R, y • (x ⊗ₜ[R] r : ⋀[R]^h V ⊗[R] R) = x ⊗ₜ[R] (y * r : R) := fun y =>
        (TensorProduct.tmul_smul (R := R) (M := ⋀[R]^h V) (N := R) y x r).symm
      exact (congrArg (projC R V h 0) (h2 y)).trans (key y)
    intro y
    have h1 : mulOnes R V 0 (y * r : R) = r • mulOnes R V 0 y := by
      rw [mul_comm]
      exact map_smul (mulOnes R V 0) r y
    rw [h1, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | succ n ih =>
    let F : Lam R V (List.replicate (n + 1) 1) →ₗ[R] HookTop R V h (n + 1) :=
      projC R V h (n + 1) ∘ₗ join R V [h] (List.replicate (n + 1) 1) ∘ₗ
        (TensorProduct.mk R (Lam R V (List.replicate (n + 1) 1)) (Lam R V [h])).flip
          (x ⊗ₜ[R] r : ⋀[R]^h V ⊗[R] Lam R V [])
    let G : Lam R V (List.replicate (n + 1) 1) →ₗ[R] HookTop R V h (n + 1) :=
      (TensorProduct.mk R (⋀[R]^h V) (SymPow R V (n + 1)) (r • x) :
        SymPow R V (n + 1) →ₗ[R] ⋀[R]^h V ⊗[R] SymPow R V (n + 1)) ∘ₗ mulOnes R V (n + 1)
    suffices key : F = G from congr($key y)
    refine TensorProduct.ext' (M := ⋀[R]^1 V) (N := Lam R V (List.replicate n 1)) (g := F) (h := G)
      fun v y => ?_
    exact congrArg (fun w => actSym R V h n (v ⊗ₜ[R] w)) (ih y)

variable {R V} in
/-- The projection of `y ⊗ z`. -/
lemma projC_join' (h n : ℕ) (w : Lam R V (List.replicate n 1) ⊗[R] Lam R V [h])
    (hw : projC R V h n (join R V [h] (List.replicate n 1) w) = 0) :
    w ∈ tensorL (Lam R V [h]) (LinearMap.ker (mulOnes R V n)) := by
  rw [← ker_rTensor_eq _ (mulOnes_surjective n), LinearMap.mem_ker]
  let ρ : SymPow R V n ⊗[R] Lam R V [h] ≃ₗ[R] ⋀[R]^h V ⊗[R] SymPow R V n :=
    (TensorProduct.comm R (SymPow R V n) (Lam R V [h])).trans
      ((TensorProduct.rid R (⋀[R]^h V)).rTensor (SymPow R V n) :
        (⋀[R]^h V ⊗[R] R) ⊗[R] SymPow R V n ≃ₗ[R] ⋀[R]^h V ⊗[R] SymPow R V n)
  apply ρ.injective
  refine Eq.trans ?_ (hw.trans (map_zero ρ).symm)
  let F : Lam R V (List.replicate n 1) ⊗[R] Lam R V [h] →ₗ[R] HookTop R V h n :=
    ρ.toLinearMap ∘ₗ (mulOnes R V n).rTensor (Lam R V [h])
  suffices key : F = projC R V h n ∘ₗ join R V [h] (List.replicate n 1) from congr($key w)
  refine TensorProduct.ext' fun y z => ?_
  let P : Lam R V [h] →ₗ[R] HookTop R V h n := F ∘ₗ TensorProduct.mk R _ (Lam R V [h]) y
  let Q : Lam R V [h] →ₗ[R] HookTop R V h n :=
    (projC R V h n ∘ₗ join R V [h] (List.replicate n 1)) ∘ₗ TensorProduct.mk R _ (Lam R V [h]) y
  suffices key : P = Q from congr($key z)
  refine TensorProduct.ext' (M := ⋀[R]^h V) (N := Lam R V []) (g := P) (h := Q) fun x r => ?_
  exact (projC_join h n y x r).symm

lemma ker_projC_le (h n : ℕ) (hk : LinearMap.ker (mulOnes R V n) ≤ ribbonRel R V (List.replicate n 1)) :
    LinearMap.ker (projC R V h n) ≤ ribbonRel R V (List.replicate n 1 ++ [h]) := by
  intro z hz
  obtain ⟨w, rfl⟩ := join_surjective R V [h] (List.replicate n 1) z
  refine join_ribbonRel R V [h] (List.replicate n 1) ⟨w, ?_, rfl⟩
  exact Submodule.map₂_le_map₂ hk le_rfl (projC_join' h n w hz)

variable {R V} in
/-- The action of `V` on the relations of the hook. -/
lemma actSym_hookMap (h n : ℕ) (v : ⋀[R]^1 V) (x : ⋀[R]^(h + 1) V) (s : SymPow R V n) :
    actSym R V h (n + 1) (v ⊗ₜ hookMap R V h n (x ⊗ₜ s)) =
      hookMap R V h (n + 1) (x ⊗ₜ mulSym R V n (v ⊗ₜ s)) := by
  let P : ⋀[R]^h V ⊗[R] ⋀[R]^1 V →ₗ[R] ⋀[R]^h V ⊗[R] SymPow R V (n + 2) :=
    (actSym R V h (n + 1) ∘ₗ TensorProduct.mk R (⋀[R]^1 V) _ v) ∘ₗ
      (mulSym R V n).lTensor (⋀[R]^h V) ∘ₗ
      (TensorProduct.assoc R (⋀[R]^h V) (⋀[R]^1 V) (SymPow R V n)).toLinearMap ∘ₗ
        (TensorProduct.mk R (⋀[R]^h V ⊗[R] ⋀[R]^1 V) (SymPow R V n)).flip s
  let Q : ⋀[R]^h V ⊗[R] ⋀[R]^1 V →ₗ[R] ⋀[R]^h V ⊗[R] SymPow R V (n + 2) :=
    (mulSym R V (n + 1)).lTensor (⋀[R]^h V) ∘ₗ
      (TensorProduct.assoc R (⋀[R]^h V) (⋀[R]^1 V) (SymPow R V (n + 1))).toLinearMap ∘ₗ
        (TensorProduct.mk R (⋀[R]^h V ⊗[R] ⋀[R]^1 V) (SymPow R V (n + 1))).flip
          (mulSym R V n (v ⊗ₜ s))
  have h1 : P = Q := by
    refine TensorProduct.ext' fun y w => ?_
    change y ⊗ₜ[R] mulSym R V (n + 1) (v ⊗ₜ mulSym R V n (w ⊗ₜ s)) =
      y ⊗ₜ[R] mulSym R V (n + 1) (w ⊗ₜ mulSym R V n (v ⊗ₜ s))
    congr 1
    apply Subtype.ext
    rw [mulSym_tmul, mulSym_tmul, mulSym_tmul, mulSym_tmul, mul_left_comm]
  exact congr($h1 (comul R V h 1 x))

lemma map_actSym_hookRel (h n : ℕ) :
    (tensorR (⋀[R]^1 V) (LinearMap.range (hookMap R V h n))).map (actSym R V h (n + 1)) =
      LinearMap.range (hookMap R V h (n + 1)) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, tensorR, Submodule.map₂_le]
    rintro v - _ ⟨w, rfl⟩
    change actSym R V h (n + 1) (v ⊗ₜ hookMap R V h n w) ∈ LinearMap.range (hookMap R V h (n + 1))
    induction w using TensorProduct.inductionOn with
    | add w w' h h' => rw [map_add, TensorProduct.tmul_add, map_add]; exact add_mem h h'
    | tmul x s => rw [actSym_hookMap]; exact ⟨_, rfl⟩
  · rintro _ ⟨w, rfl⟩
    induction w using TensorProduct.inductionOn with
    | add w w' h h' => rw [map_add]; exact add_mem h h'
    | tmul x s =>
      obtain ⟨u, rfl⟩ := mulSym_surjective n s
      induction u using TensorProduct.inductionOn with
      | add u u' h h' => rw [map_add, TensorProduct.tmul_add, map_add]; exact add_mem h h'
      | tmul v s =>
        rw [← actSym_hookMap]
        exact ⟨_, Submodule.apply_mem_map₂ _ trivial ⟨_, rfl⟩, rfl⟩

end

/-- The projection of the relations of the factors after the first. -/
lemma map_tensorR {A B C D : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D] (g : B →ₗ[R] C)
    (f : A ⊗[R] C →ₗ[R] D) (P : Submodule R B) :
    (tensorR A P).map (f ∘ₗ g.lTensor A) = (tensorR A (P.map g)).map f := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, tensorR, Submodule.map₂_le]
    rintro a - p hp
    refine Submodule.mem_comap.mpr (Submodule.mem_map.mpr ⟨a ⊗ₜ g p, ?_, rfl⟩)
    exact Submodule.apply_mem_map₂ _ trivial ⟨p, hp, rfl⟩
  · rw [Submodule.map_le_iff_le_comap, tensorR, Submodule.map₂_le]
    rintro a - _ ⟨p, hp, rfl⟩
    refine Submodule.mem_comap.mpr (Submodule.mem_map.mpr ⟨a ⊗ₜ p, ?_, rfl⟩)
    exact Submodule.apply_mem_map₂ _ trivial hp

lemma range_units_smul {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (u : ℤˣ) (f : A →ₗ[R] B) : LinearMap.range (u • f) = LinearMap.range f := by
  have h1 : ∀ (u : ℤˣ) (f : A →ₗ[R] B), LinearMap.range (u • f) ≤ LinearMap.range f := by
    rintro u f _ ⟨x, rfl⟩
    exact ⟨u • x, map_zsmul_unit f u x⟩
  refine le_antisymm (h1 u f) ?_
  have h2 := h1 u (u • f)
  rwa [smul_smul, Int.units_mul_self, one_smul] at h2

/-- The cut between the last `1` and `h`. -/
lemma map_projC_here_one (h : ℕ) :
    (LinearMap.range ((Cut.here 1 h []).map R (Fin N → R))).map (projC R (Fin N → R) h 1) =
      LinearMap.range (hookMap R (Fin N → R) h 0) := by
  -- the two maps agree up to a sign and the identification `1 + h = h + 1`
  let Φ : Lam R (Fin N → R) [1 + h] →ₗ[R] ⋀[R]^(h + 1) (Fin N → R) ⊗[R] SymPow R (Fin N → R) 0 :=
    (TensorProduct.map (powCast (add_comm 1 h)).toLinearMap (mulOnes R (Fin N → R) 0) :
      ⋀[R]^(1 + h) (Fin N → R) ⊗[R] Lam R (Fin N → R) [] →ₗ[R] _)
  have hΦ : Function.Surjective Φ :=
    TensorProduct.map_surjective (LinearEquiv.surjective _) (mulOnes_surjective 0)
  let F : Lam R (Fin N → R) [1 + h] →ₗ[R] ⋀[R]^h (Fin N → R) ⊗[R] SymPow R (Fin N → R) 1 :=
    projC R (Fin N → R) h 1 ∘ₗ (Cut.here 1 h []).map R (Fin N → R)
  have key : F = (((-1 : ℤˣ) ^ (h * 1)) • hookMap R (Fin N → R) h 0) ∘ₗ Φ := by
    refine TensorProduct.ext' (M := ⋀[R]^(1 + h) (Fin N → R)) (N := Lam R (Fin N → R) [])
      (g := F) (h := (((-1 : ℤˣ) ^ (h * 1)) • hookMap R (Fin N → R) h 0) ∘ₗ Φ) fun x r => ?_
    let P : ⋀[R]^1 (Fin N → R) ⊗[R] ⋀[R]^h (Fin N → R) →ₗ[R]
        ⋀[R]^h (Fin N → R) ⊗[R] SymPow R (Fin N → R) 1 :=
      projC R (Fin N → R) h 1 ∘ₗ
        ((TensorProduct.assoc R (⋀[R]^1 (Fin N → R)) (⋀[R]^h (Fin N → R))
          (Lam R (Fin N → R) [])).toLinearMap ∘ₗ
          (TensorProduct.mk R _ (Lam R (Fin N → R) [])).flip r :
          ⋀[R]^1 (Fin N → R) ⊗[R] ⋀[R]^h (Fin N → R) →ₗ[R]
            ⋀[R]^1 (Fin N → R) ⊗[R] (⋀[R]^h (Fin N → R) ⊗[R] Lam R (Fin N → R) []))
    let Q : ⋀[R]^h (Fin N → R) ⊗[R] ⋀[R]^1 (Fin N → R) →ₗ[R]
        ⋀[R]^h (Fin N → R) ⊗[R] SymPow R (Fin N → R) 1 :=
      (mulSym R (Fin N → R) 0).lTensor (⋀[R]^h (Fin N → R)) ∘ₗ
        (TensorProduct.assoc R (⋀[R]^h (Fin N → R)) (⋀[R]^1 (Fin N → R))
          (SymPow R (Fin N → R) 0)).toLinearMap ∘ₗ
          (TensorProduct.mk R _ (SymPow R (Fin N → R) 0)).flip (mulOnes R (Fin N → R) 0 r)
    have h1 : P = Q ∘ₗ (TensorProduct.comm R (⋀[R]^1 (Fin N → R)) (⋀[R]^h (Fin N → R))).toLinearMap :=
      TensorProduct.ext' fun y z => rfl
    refine (congr($h1 (comul R (Fin N → R) 1 h x))).trans ?_
    refine (congrArg Q (comul_swap 1 h x)).trans ?_
    rw [map_zsmul_unit]
    rfl
  refine (LinearMap.range_comp _ _).symm.trans ((congrArg LinearMap.range key).trans ?_)
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hΦ)]
  exact range_units_smul (A := ⋀[R]^(h + 1) (Fin N → R) ⊗[R] SymPow R (Fin N → R) 0)
    (B := ⋀[R]^h (Fin N → R) ⊗[R] SymPow R (Fin N → R) 1) ((-1 : ℤˣ) ^ (h * 1))
    (hookMap R (Fin N → R) h 0)

/-- Two letters of `⋀² V` commute in `Sym V`. -/
lemma actSym_comul (h n : ℕ) (x : ⋀[R]^(1 + 1) V) (T : ⋀[R]^h V ⊗[R] SymPow R V n) :
    (actSym R V h (n + 1) ∘ₗ (actSym R V h n).lTensor (⋀[R]^1 V))
      (TensorProduct.assoc R _ _ _ (comul R V 1 1 x ⊗ₜ[R] T)) = 0 := by
  induction T using TensorProduct.inductionOn with
  | add T T' h h' => rw [TensorProduct.tmul_add, map_add, map_add, h, h', add_zero]
  | tmul z s =>
    let μ : ⋀[R]^1 V ⊗[R] ⋀[R]^1 V →ₗ[R] SymPow R V (n + 2) :=
      (mulSym R V (n + 1) ∘ₗ (mulSym R V n).lTensor (⋀[R]^1 V)) ∘ₗ
        (TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ (TensorProduct.mk R _ (SymPow R V n)).flip s
    let P : ⋀[R]^1 V ⊗[R] ⋀[R]^1 V →ₗ[R] ⋀[R]^h V ⊗[R] SymPow R V (n + 2) :=
      (actSym R V h (n + 1) ∘ₗ (actSym R V h n).lTensor (⋀[R]^1 V)) ∘ₗ
        (TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ
          (TensorProduct.mk R _ (⋀[R]^h V ⊗[R] SymPow R V n)).flip (z ⊗ₜ s)
    have h1 : P = TensorProduct.mk R _ _ z ∘ₗ μ := TensorProduct.ext' fun v v' => rfl
    have h2 : (SymPow R V (n + 2)).subtype ∘ₗ μ = (LinearMap.mulRight R (s : SymmetricAlgebra R V)) ∘ₗ
        LinearMap.mul' R (SymmetricAlgebra R V) ∘ₗ TensorProduct.map (iota1 R V) (iota1 R V) := by
      refine TensorProduct.ext' fun v v' => ?_
      change iota1 R V v * (iota1 R V v' * (s : SymmetricAlgebra R V)) =
        iota1 R V v * iota1 R V v' * (s : SymmetricAlgebra R V)
      rw [mul_assoc]
    have h3 : μ (comul R V 1 1 x) = 0 := by
      apply Subtype.ext
      refine (congr($h2 (comul R V 1 1 x))).trans ?_
      change LinearMap.mul' R (SymmetricAlgebra R V) (TensorProduct.map (iota1 R V) (iota1 R V)
        (comul R V 1 1 x)) * (s : SymmetricAlgebra R V) = 0
      rw [mul_comul_one_one, zero_mul]
    refine (congr($h1 (comul R V 1 1 x))).trans ?_
    rw [LinearMap.comp_apply, h3, map_zero]

variable (R V) in
/-- `projC` once more, the list written out. -/
noncomputable def projC2 (h n : ℕ) :
    Lam R V (1 :: 1 :: (List.replicate n 1 ++ [h])) →ₗ[R] HookTop R V h (n + 2) := projC R V h (n + 2)

/-- The cut between two ones is killed. -/
lemma map_projC_here_two (h n : ℕ) :
    (LinearMap.range ((Cut.here 1 1 (List.replicate n 1 ++ [h])).map R V)).map
      (projC2 R V h n) = ⊥ := by
  let F : Lam R V ((1 + 1) :: (List.replicate n 1 ++ [h])) →ₗ[R] ⋀[R]^h V ⊗[R] SymPow R V (n + 2) :=
    projC2 R V h n ∘ₗ
      (Cut.here 1 1 (List.replicate n 1 ++ [h])).map R V
  have key : F = 0 := by
    refine TensorProduct.ext' (M := ⋀[R]^(1 + 1) V) (N := Lam R V (List.replicate n 1 ++ [h]))
      (g := F) (h := 0) fun x y => ?_
    let P : ⋀[R]^1 V ⊗[R] ⋀[R]^1 V →ₗ[R] ⋀[R]^h V ⊗[R] SymPow R V (n + 2) :=
      projC2 R V h n ∘ₗ
        ((TensorProduct.assoc R (⋀[R]^1 V) (⋀[R]^1 V) (Lam R V (List.replicate n 1 ++ [h]))).toLinearMap ∘ₗ
          (TensorProduct.mk R _ (Lam R V (List.replicate n 1 ++ [h]))).flip y :
          ⋀[R]^1 V ⊗[R] ⋀[R]^1 V →ₗ[R]
            ⋀[R]^1 V ⊗[R] (⋀[R]^1 V ⊗[R] Lam R V (List.replicate n 1 ++ [h])))
    let Q : ⋀[R]^1 V ⊗[R] ⋀[R]^1 V →ₗ[R] ⋀[R]^h V ⊗[R] SymPow R V (n + 2) :=
      (actSym R V h (n + 1) ∘ₗ (actSym R V h n).lTensor (⋀[R]^1 V)) ∘ₗ
        (TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ
          (TensorProduct.mk R _ (⋀[R]^h V ⊗[R] SymPow R V n)).flip (projC R V h n y)
    have h1 : P = Q := TensorProduct.ext' fun v v' => rfl
    exact (congr($h1 (comul R V 1 1 x))).trans (actSym_comul h n x (projC R V h n y))
  refine (LinearMap.range_comp _ _).symm.trans ((congrArg LinearMap.range key).trans ?_)
  exact LinearMap.range_zero

/-- The image of the relations. -/
lemma map_projC (h n : ℕ) :
    (ribbonRel R (Fin N → R) (List.replicate n 1 ++ [h])).map (projC R (Fin N → R) h n) =
      hookRel R (Fin N → R) h n := by
  have h0 : ribbonRel R (Fin N → R) [h] = ⊥ := by
    rw [ribbonRel_cons, ribbonRel_nil]
    refine (bot_sup_eq _).trans ?_
    exact Submodule.map₂_bot_right _ _
  induction n with
  | zero =>
    change (ribbonRel R (Fin N → R) [h]).map _ = _
    rw [h0, Submodule.map_bot]
    rfl
  | succ n ih =>
    have h1 : ((tensorR (⋀[R]^1 (Fin N → R)) (ribbonRel R (Fin N → R) (List.replicate n 1 ++ [h])) :
        Submodule R (⋀[R]^1 (Fin N → R) ⊗[R] Lam R (Fin N → R) (List.replicate n 1 ++ [h])))).map
          (projC R (Fin N → R) h (n + 1)) =
        (tensorR (⋀[R]^1 (Fin N → R)) (hookRel R (Fin N → R) h n)).map (actSym R (Fin N → R) h n) := by
      rw [← ih]
      exact map_tensorR (A := ⋀[R]^1 (Fin N → R)) (B := Lam R (Fin N → R) (List.replicate n 1 ++ [h]))
        (C := HookTop R (Fin N → R) h n) (D := HookTop R (Fin N → R) h (n + 1))
        (projC R (Fin N → R) h n) (actSym R (Fin N → R) h n) _
    have h2 := ribbonRel_cons R (Fin N → R) 1 (List.replicate n 1 ++ [h])
    refine (congrArg (Submodule.map (projC R (Fin N → R) h (n + 1))) h2).trans ?_
    refine (Submodule.map_sup _ _ _).trans ((congrArg₂ (· ⊔ ·) rfl h1).trans ?_)
    rcases n with _ | n
    · have h3 : (tensorR (⋀[R]^1 (Fin N → R)) (hookRel R (Fin N → R) h 0)).map
          (actSym R (Fin N → R) h 0) = ⊥ := by
        have h4 : tensorR (⋀[R]^1 (Fin N → R)) (hookRel R (Fin N → R) h 0) = ⊥ :=
          Submodule.map₂_bot_right _ _
        exact (congrArg (Submodule.map (actSym R (Fin N → R) h 0)) h4).trans (Submodule.map_bot _)
      exact (congrArg₂ (· ⊔ ·) (map_projC_here_one h) h3).trans (sup_bot_eq _)
    · refine (congrArg₂ (· ⊔ ·) (map_projC_here_two h n) (map_actSym_hookRel R _ h n)).trans
        (bot_sup_eq _)

/-- **The ribbon module with the columns `1, …, 1, h` (`n` ones) is the hook with column `h` and row
`n + 1`.** -/
noncomputable def ribbonHook' (R : Type u) [CommRing R] (N h n : ℕ) :
    Ribbon R (Fin N → R) (List.replicate n 1 ++ [h]) ≃ₗ[R] Hook R (Fin N → R) h n :=
  quotAlong (projC R (Fin N → R) h n) (projC_surjective R _ h n)
    (ribbonRel R (Fin N → R) (List.replicate n 1 ++ [h])) (hookRel R (Fin N → R) h n)
    (ker_projC_le R _ h n (ker_mulOnes R N n).le) (map_projC h n)

end

end Thimbles.Model
