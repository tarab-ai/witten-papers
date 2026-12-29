-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProj.Exact

/-!
# The comultiplication and the contractions `∂_i`

* `comul_one_left`: `(e_i^* ⊗ id) (comul 1 p x) = ∂_i x`;
* `comul_one_right`: `(id ⊗ e_i^*) (comul b 1 x) = (-1)^b ∂_i x`;
* `comul_assoc_del`: `(∂_i ⊗ id) (comul (b+1) q x) = (-1)^b (id ⊗ ∂_i) (comul b (q+1) x)`.

All three are proved by pairing with sequences of coordinate functions.
-/

universe u

open MvPolynomial Thimbles
open scoped TensorProduct

namespace ThimblesProj

variable {R : Type u} [CommRing R] {N : ℕ}

/-- The `i`-th coordinate function `e_i^*` on `R^N`. -/
noncomputable abbrev prj (R : Type u) [CommRing R] {N : ℕ} (i : Fin N) :
    Module.Dual R (Fin N → R) := LinearMap.proj i

/-- The sequence of coordinate functions of a list of indices, continued by `0`. -/
noncomputable def sq (R : Type u) [CommRing R] {N : ℕ} (l : List (Fin N)) (k : ℕ) :
    Module.Dual R (Fin N → R) :=
  if h : k < l.length then prj R l[k] else 0

lemma sq_cons_zero (i : Fin N) (l : List (Fin N)) : sq R (i :: l) 0 = prj R i := by
  simp [sq]

lemma sq_cons_succ (i : Fin N) (l : List (Fin N)) (k : ℕ) : sq R (i :: l) (k + 1) = sq R l k := by
  simp [sq]

lemma sq_append_left (l l' : List (Fin N)) {k : ℕ} (h : k < l.length) :
    sq R (l ++ l') k = sq R l k := by
  have : k < l.length + l'.length := by omega
  simp [sq, h, this]

lemma sq_append_right (l l' : List (Fin N)) (k : ℕ) :
    sq R (l ++ l') (k + l.length) = sq R l' k := by
  by_cases h : k < l'.length
  · have h1 : k + l.length < l.length + l'.length := by omega
    simp [sq, h, h1]
  · have h1 : ¬ (k + l.length < l.length + l'.length) := by omega
    simp [sq, h, h1]

lemma pair_congr {h : ℕ} {f g : ℕ → Module.Dual R (Fin N → R)} (hfg : ∀ k < h, f k = g k) :
    pair h f = pair h g := by
  rw [pair, pair]
  congr 2
  ext1 i
  exact hfg i i.2

/-- The coordinates of an element of `⋀^h` are its pairings with coordinate functions. -/
lemma repr_eq_pair {h : ℕ} (y : ⋀[R]^h (Fin N → R)) {J : Finset (Fin N)} (hJ : J.card = h) :
    (eb R N).repr (y : EA R N) J = pair h (sq R (J.sort (· ≤ ·))) y := by
  have h1 : (eb R N).repr (y : EA R N) J =
      ((Pi.basisFun R (Fin N)).exteriorPower h).repr y ⟨J, hJ⟩ := by
    have h2 : ((eb R N).coord J) ∘ₗ (⋀[R]^h (Fin N → R)).subtype =
        ((Pi.basisFun R (Fin N)).exteriorPower h).coord ⟨J, hJ⟩ := by
      refine ((Pi.basisFun R (Fin N)).exteriorPower h).ext fun s => ?_
      rw [LinearMap.comp_apply, Submodule.subtype_apply, coe_exteriorPower_basis,
        Module.Basis.coord_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
        Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
      congr 1
      exact propext ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    exact congrArg (fun φ => φ y) h2
  rw [h1, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual, exteriorPower.ιMulti_family,
    pair]
  congr 3
  ext1 i
  have h3 : (i : ℕ) < (J.sort (· ≤ ·)).length := by rw [Finset.length_sort, hJ]; exact i.2
  rw [Function.comp_apply, sq, dite_eq_left h3, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  refine LinearMap.ext fun v => ?_
  change v (Finset.orderEmbOfFin J hJ i) = v _
  rw [Finset.orderEmbOfFin_apply]
  rfl

lemma repr_eq_zero {h : ℕ} (y : ⋀[R]^h (Fin N → R)) {J : Finset (Fin N)} (hJ : J.card ≠ h) :
    (eb R N).repr (y : EA R N) J = 0 :=
  (mem_exteriorPower_iff _).mp y.2 J hJ

/-- The contraction of a decomposable element. -/
lemma contract_ιMulti (d : Module.Dual R (Fin N → R)) (p : ℕ) (v : Fin (p + 1) → Fin N → R) :
    (CliffordAlgebra.contractLeft d (ExteriorAlgebra.ιMulti R (p + 1) v) : EA R N) =
      ∑ k : Fin (p + 1), ((-1) ^ (k : ℕ) * d (v k)) • ExteriorAlgebra.ιMulti R p (v ∘ k.succAbove) := by
  induction p with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    refine (CliffordAlgebra.contractLeft_ι_mul _ _ _).trans ?_
    simp
  | succ p ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    refine (CliffordAlgebra.contractLeft_ι_mul _ _ _).trans ?_
    rw [ih, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, Fin.sum_univ_succ (n := p + 1)]
    congr 1
    · simp only [Fin.val_zero, pow_zero, one_mul]
      rfl
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [ExteriorAlgebra.ιMulti_succ_apply (v := v ∘ k.succ.succAbove), mul_smul_comm, ← neg_smul,
        Fin.val_succ, pow_succ]
      congr 1
      · simp [Matrix.vecTail]
      have h1 : (v ∘ k.succ.succAbove) 0 = v 0 := by simp
      have h2 : Matrix.vecTail (v ∘ k.succ.succAbove) = Matrix.vecTail v ∘ k.succAbove := by
        funext j
        simp [Matrix.vecTail]
      rw [h1, h2]

/-- The Laplace expansion along the first covector. -/
lemma pair_succ {p : ℕ} (f : ℕ → Module.Dual R (Fin N → R)) (x : ⋀[R]^(p + 1) (Fin N → R)) :
    pair (p + 1) f x = pair p (fun k => f (k + 1)) (ExteriorAlgebra.toExteriorPower R _ p
      (CliffordAlgebra.contractLeft (f 0) (x : EA R N))) := by
  suffices h : pair (p + 1) f = (pair p fun k => f (k + 1)) ∘ₗ
      (ExteriorAlgebra.toExteriorPower R _ p) ∘ₗ (CliffordAlgebra.contractLeft (f 0) ∘ₗ
      (⋀[R]^(p + 1) (Fin N → R)).subtype) from congr($h x)
  apply exteriorPower.linearMap_ext
  ext v
  change pair (p + 1) f (exteriorPower.ιMulti R (p + 1) v) = pair p (fun k => f (k + 1))
    (ExteriorAlgebra.toExteriorPower R _ p (CliffordAlgebra.contractLeft (f 0)
      (ExteriorAlgebra.ιMulti R (p + 1) v)))
  rw [contract_ιMulti, map_sum, map_sum, pair_ιMulti, Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, ← exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.toExteriorPower_coe,
    pair_ιMulti, smul_eq_mul]
  rfl

/-- `∂_i` lowers the degree by one. -/
lemma del_mem {p : ℕ} (i : Fin N) (x : ⋀[R]^(p + 1) (Fin N → R)) :
    del R N i (x : EA R N) ∈ ⋀[R]^p (Fin N → R) := by
  rw [mem_exteriorPower_iff]
  intro J hJ
  rw [eb_repr_del]
  split_ifs with hi
  · rfl
  · rw [repr_eq_zero, smul_zero]
    rw [Finset.card_insert_of_notMem hi]
    omega

lemma del_zero_mem (i : Fin N) (x : ⋀[R]^0 (Fin N → R)) : del R N i (x : EA R N) = 0 := by
  refine (eb R N).repr.injective (Finsupp.ext fun J => ?_)
  rw [eb_repr_del, map_zero]
  split_ifs with hi
  · rfl
  · rw [repr_eq_zero, smul_zero]
    · rfl
    · rw [Finset.card_insert_of_notMem hi]
      omega

lemma pair_cons {p : ℕ} (i : Fin N) (l : List (Fin N)) (x : ⋀[R]^(p + 1) (Fin N → R)) :
    pair (p + 1) (sq R (i :: l)) x = pair p (sq R l) ⟨del R N i (x : EA R N), del_mem i x⟩ := by
  rw [pair_succ, sq_cons_zero]
  simp only [sq_cons_succ]
  congr 1
  exact ExteriorAlgebra.toExteriorPower_coe (R := R) (M := Fin N → R) p ⟨_, del_mem i x⟩

/-- The coordinates of `∂_i x` as pairings, the index `i` in front. -/
lemma repr_del_eq_pair {p : ℕ} (i : Fin N) (x : ⋀[R]^(p + 1) (Fin N → R)) {J : Finset (Fin N)}
    (hJ : J.card = p) :
    (eb R N).repr (del R N i (x : EA R N)) J =
      pair (p + 1) (sq R (i :: J.sort (· ≤ ·))) x := by
  rw [pair_cons, ← repr_eq_pair _ hJ]

/-- Moving one covector through the others gives a sign. -/
lemma pair_concat {p : ℕ} (i : Fin N) (l : List (Fin N)) (hl : l.length = p)
    (x : ⋀[R]^(p + 1) (Fin N → R)) :
    pair (p + 1) (sq R (l ++ [i])) x = (-1) ^ p * pair (p + 1) (sq R (i :: l)) x := by
  have h1 : (fun k : Fin (p + 1) => sq R (l ++ [i]) k) =
      (fun k : Fin (p + 1) => sq R (i :: l) k) ∘ finRotate (p + 1) := by
    funext k
    induction k using Fin.lastCases with
    | last =>
      rw [Function.comp_apply, finRotate_last, Fin.val_zero, sq_cons_zero, Fin.val_last, ← hl]
      have := sq_append_right (R := R) l [i] 0
      rw [zero_add, sq_cons_zero] at this
      exact this
    | cast k =>
      have h2 : finRotate (p + 1) k.castSucc = k.succ := by
        rw [finRotate_apply, Fin.coeSucc_eq_succ]
      rw [Function.comp_apply, h2, Fin.val_succ, sq_cons_succ, Fin.val_castSucc,
        sq_append_left _ _ (by rw [hl]; exact k.2)]
  rw [pair, pair, h1, AlternatingMap.map_perm, sign_finRotate, Units.smul_def, map_zsmul]
  simp

lemma pair_tensor {a b : ℕ} (f g : ℕ → Module.Dual R (Fin N → R)) 
    (x : ⋀[R]^(a + b) (Fin N → R)) (F : ℕ → Module.Dual R (Fin N → R))
    (hf : ∀ k < a, f k = F k) (hg : ∀ k, g k = F (k + a)) :
    LinearMap.mul' R R (TensorProduct.map (pair a f) (pair b g) (comul R _ a b x)) =
      pair (a + b) F x := by
  rw [← pair_comul, pair_congr hf]
  congr 4
  ext1 k
  exact hg k

/-- The first vector of `comul 1 p x`, paired with the `i`-th coordinate function. -/
theorem comul_one_left {p : ℕ} (i : Fin N) (x : ⋀[R]^(1 + p) (Fin N → R)) :
    TensorProduct.lid R (EA R N) (TensorProduct.map (pair 1 fun _ => prj R i)
      (⋀[R]^p (Fin N → R)).subtype (comul R _ 1 p x)) = del R N i (x : EA R N) := by
  refine (eb R N).repr.injective (Finsupp.ext fun J => ?_)
  have key : ∀ (g : ⋀[R]^p (Fin N → R) →ₗ[R] R)
      (_ : (eb R N).coord J ∘ₗ (⋀[R]^p (Fin N → R)).subtype = g) (t),
      (eb R N).repr (TensorProduct.lid R (EA R N) (TensorProduct.map (pair 1 fun _ =>
        prj R i) (⋀[R]^p (Fin N → R)).subtype t)) J =
      LinearMap.mul' R R (TensorProduct.map (pair 1 fun _ => prj R i) g t) := by
    rintro g rfl t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, add_apply, hx, hy]
    | tmul v y => simp
  by_cases hJ : J.card = p
  · rw [key (pair p (sq R (J.sort (· ≤ ·)))) (LinearMap.ext fun y => repr_eq_pair y hJ),
      pair_tensor _ _ x (sq R (i :: J.sort (· ≤ ·)))
      (fun k hk => by obtain rfl : k = 0 := by omega
                      exact (sq_cons_zero _ _).symm) (fun k => (sq_cons_succ _ _ _).symm)]
    have : ∀ (n : ℕ) (hn : n = p + 1) (x : ⋀[R]^n (Fin N → R)),
        pair n (sq R (i :: J.sort (· ≤ ·))) x = (eb R N).repr (del R N i (x : EA R N)) J := by
      rintro n rfl x
      exact (repr_del_eq_pair i x hJ).symm
    exact this _ (add_comm _ _) x
  · rw [key 0 (LinearMap.ext fun y => repr_eq_zero y hJ), TensorProduct.map_zero_right, LinearMap.zero_apply,
      map_zero, eb_repr_del]
    split_ifs with hi
    · rfl
    · rw [repr_eq_zero, smul_zero]
      rw [Finset.card_insert_of_notMem hi]
      omega

/-- The last vector of `comul b 1 x`, paired with the `i`-th coordinate function. -/
theorem comul_one_right {b : ℕ} (i : Fin N) (x : ⋀[R]^(b + 1) (Fin N → R)) :
    TensorProduct.rid R (EA R N) (TensorProduct.map (⋀[R]^b (Fin N → R)).subtype
      (pair 1 fun _ => prj R i) (comul R _ b 1 x)) =
      ((-1) ^ b : R) • del R N i (x : EA R N) := by
  refine (eb R N).repr.injective (Finsupp.ext fun J => ?_)
  have key : ∀ (g : ⋀[R]^b (Fin N → R) →ₗ[R] R)
      (_ : (eb R N).coord J ∘ₗ (⋀[R]^b (Fin N → R)).subtype = g) (t),
      (eb R N).repr (TensorProduct.rid R (EA R N) (TensorProduct.map
        (⋀[R]^b (Fin N → R)).subtype (pair 1 fun _ => prj R i) t)) J =
      LinearMap.mul' R R (TensorProduct.map g (pair 1 fun _ => prj R i) t) := by
    rintro g rfl t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, add_apply, hx, hy]
    | tmul v y => simp [mul_comm]
  rw [map_smul, smul_apply, smul_eq_mul]
  by_cases hJ : J.card = b
  · have hl : (J.sort (· ≤ ·)).length = b := by rw [Finset.length_sort, hJ]
    rw [key (pair b (sq R (J.sort (· ≤ ·)))) (LinearMap.ext fun y => repr_eq_pair y hJ),
      ← pair_congr (h := 1) (f := sq R [i]) (fun k hk => by
        obtain rfl : k = 0 := by omega
        exact sq_cons_zero _ _),
      pair_tensor _ _ x (sq R (J.sort (· ≤ ·) ++ [i]))
      (fun k hk => (sq_append_left _ _ (by omega)).symm)
      (fun k => by rw [← hl]; exact (sq_append_right _ _ _).symm),
      pair_concat i _ hl, repr_del_eq_pair i x hJ]
  · rw [key 0 (LinearMap.ext fun y => repr_eq_zero y hJ), TensorProduct.map_zero_left, LinearMap.zero_apply,
      map_zero, eb_repr_del]
    split_ifs with hi
    · rw [mul_zero]
    · rw [repr_eq_zero, smul_zero, mul_zero]
      rw [Finset.card_insert_of_notMem hi]
      omega

/-- `∂_i` as a map `⋀^(p+1) → ⋀V`. -/
noncomputable def delP (R : Type u) [CommRing R] {N : ℕ} (i : Fin N) (p : ℕ) :
    ⋀[R]^p (Fin N → R) →ₗ[R] EA R N :=
  del R N i ∘ₗ (⋀[R]^p (Fin N → R)).subtype

/-- The coordinates of `(g ⊗ h) t` in `⋀V ⊗ ⋀V`. -/
lemma repr_map {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {J K : Finset (Fin N)} {g : A →ₗ[R] EA R N} {h : B →ₗ[R] EA R N} {g' : A →ₗ[R] R}
    {h' : B →ₗ[R] R} (hg : (eb R N).coord J ∘ₗ g = g') (hh : (eb R N).coord K ∘ₗ h = h')
    (t : A ⊗[R] B) :
    ((eb R N).tensorProduct (eb R N)).repr (TensorProduct.map g h t) (J, K) =
      LinearMap.mul' R R (TensorProduct.map g' h' t) := by
  subst hg hh
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, add_apply, hx, hy]
  | tmul v y => simp [mul_comm]

lemma pair_coe {n n' : ℕ} (h : n = n') (F : ℕ → Module.Dual R (Fin N → R))
    (x : ⋀[R]^n (Fin N → R)) (x' : ⋀[R]^n' (Fin N → R)) (hx : (x : EA R N) = x') :
    pair n F x = pair n' F x' := by
  subst h
  rw [Subtype.ext hx]

private lemma assoc_aux {b q : ℕ} (i : Fin N) (x : ⋀[R]^(b + 1 + q) (Fin N → R))
    {l l' : List (Fin N)} (hl : l.length = b) :
    LinearMap.mul' R R (TensorProduct.map (((-1 : R) ^ b) • pair (b + 1) (sq R (l ++ [i])))
      (pair q (sq R l')) (comul R _ (b + 1) q x)) =
      (-1) ^ b * pair (b + 1 + q) (sq R (l ++ [i] ++ l')) x := by
  rw [TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul, smul_eq_mul]
  congr 1
  refine pair_tensor _ _ x (sq R (l ++ [i] ++ l'))
    (fun k hk => (sq_append_left _ _ (by simp [hl, hk])).symm) (fun k => ?_)
  have : b + 1 = (l ++ [i]).length := by simp [hl]
  rw [this]
  exact (sq_append_right _ _ _).symm

private lemma assoc_aux' {b q : ℕ} (i : Fin N) (x : ⋀[R]^(b + (q + 1)) (Fin N → R))
    {l l' : List (Fin N)} (hl : l.length = b) :
    LinearMap.mul' R R (TensorProduct.map (pair b (sq R l))
      (pair (q + 1) (sq R (i :: l'))) (comul R _ b (q + 1) x)) =
      pair (b + (q + 1)) (sq R (l ++ [i] ++ l')) x := by
  refine pair_tensor _ _ x (sq R (l ++ [i] ++ l')) (fun k hk => ?_) (fun k => ?_)
  · rw [List.append_assoc]
    exact (sq_append_left _ _ (by omega)).symm
  · rw [List.append_assoc, ← hl]
    exact (sq_append_right _ _ _).symm

lemma coord_subtype {p : ℕ} {J : Finset (Fin N)} (hJ : J.card = p) :
    (eb R N).coord J ∘ₗ (⋀[R]^p (Fin N → R)).subtype = pair p (sq R (J.sort (· ≤ ·))) :=
  LinearMap.ext fun y => repr_eq_pair y hJ

lemma coord_subtype_of_ne {p : ℕ} {J : Finset (Fin N)} (hJ : J.card ≠ p) :
    (eb R N).coord J ∘ₗ (⋀[R]^p (Fin N → R)).subtype = 0 :=
  LinearMap.ext fun y => repr_eq_zero y hJ

lemma coord_delP {p : ℕ} (i : Fin N) {J : Finset (Fin N)} (hJ : J.card = p) :
    (eb R N).coord J ∘ₗ delP R i (p + 1) = pair (p + 1) (sq R (i :: J.sort (· ≤ ·))) :=
  LinearMap.ext fun y => repr_del_eq_pair i y hJ

lemma coord_delP' {p : ℕ} (i : Fin N) {J : Finset (Fin N)} (hJ : J.card = p) :
    (eb R N).coord J ∘ₗ delP R i (p + 1) =
      ((-1 : R) ^ p) • pair (p + 1) (sq R (J.sort (· ≤ ·) ++ [i])) := by
  rw [coord_delP i hJ]
  refine LinearMap.ext fun y => ?_
  have hs : ((-1 : R) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; simp
  rw [LinearMap.smul_apply, pair_concat i _ (by rw [Finset.length_sort, hJ]), smul_eq_mul,
    ← mul_assoc, hs, one_mul]

lemma coord_delP_of_ne {p : ℕ} (i : Fin N) {J : Finset (Fin N)} (hJ : J.card ≠ p) :
    (eb R N).coord J ∘ₗ delP R i (p + 1) = 0 :=
  LinearMap.ext fun y => (mem_exteriorPower_iff _).mp (del_mem i y) J hJ

/-- Coassociativity in the form that is needed below: the contraction of the first part of
`comul (b+1) q x` with `e_i^*` is, up to sign, the contraction of the second part of
`comul b (q+1) x`. The elements `x`, `x'` are the same element of `⋀^(b+1+q)`. -/
theorem comul_assoc_del {b q : ℕ} (i : Fin N) (x : ⋀[R]^(b + 1 + q) (Fin N → R))
    (x' : ⋀[R]^(b + (q + 1)) (Fin N → R)) (hx : (x : EA R N) = x') :
    TensorProduct.map (delP R i (b + 1)) (⋀[R]^q (Fin N → R)).subtype (comul R _ (b + 1) q x) =
      ((-1) ^ b : R) • TensorProduct.map (⋀[R]^b (Fin N → R)).subtype (delP R i (q + 1))
        (comul R _ b (q + 1) x') := by
  refine ((eb R N).tensorProduct (eb R N)).repr.injective (Finsupp.ext fun ⟨J, K⟩ => ?_)
  rw [map_smul, smul_apply, smul_eq_mul]
  by_cases hJ : J.card = b
  · by_cases hK : K.card = q
    · have hl : (J.sort (· ≤ ·)).length = b := by rw [Finset.length_sort, hJ]
      have e1 := repr_map (coord_delP' i hJ) (coord_subtype hK) (comul R (Fin N → R) (b + 1) q x)
      have e2 := repr_map (g := (⋀[R]^b (Fin N → R)).subtype) (h := delP R i (q + 1))
        (g' := pair b (sq R (J.sort (· ≤ ·)))) (h' := pair (q + 1) (sq R (i :: K.sort (· ≤ ·))))
        (coord_subtype hJ) (coord_delP i hK) (comul R (Fin N → R) b (q + 1) x')
      have e3 := pair_coe (by omega) (sq R (J.sort (· ≤ ·) ++ [i] ++ K.sort (· ≤ ·))) x x' hx
      exact e1.trans ((assoc_aux i x hl).trans
        (congrArg (fun z => (-1 : R) ^ b * z) (e3.trans ((assoc_aux' i x' hl).symm.trans e2.symm))))
    · have e1 := repr_map (J := J) (g := delP R i (b + 1)) rfl (coord_subtype_of_ne hK)
        (comul R (Fin N → R) (b + 1) q x)
      have e2 := repr_map (J := J) (g := (⋀[R]^b (Fin N → R)).subtype) rfl (coord_delP_of_ne i hK)
        (comul R (Fin N → R) b (q + 1) x')
      rw [TensorProduct.map_zero_right, LinearMap.zero_apply, map_zero] at e1 e2
      rw [e1, e2, mul_zero]
  · have e1 := repr_map (K := K) (h := (⋀[R]^q (Fin N → R)).subtype) (coord_delP_of_ne i hJ) rfl
      (comul R (Fin N → R) (b + 1) q x)
    have e2 := repr_map (K := K) (h := delP R i (q + 1)) (coord_subtype_of_ne hJ) rfl
      (comul R (Fin N → R) b (q + 1) x')
    rw [TensorProduct.map_zero_left, LinearMap.zero_apply, map_zero] at e1 e2
    rw [e1, e2, mul_zero]

end ThimblesProj
