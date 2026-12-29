-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesModel.Theory

/-!
# The contribution of a web with two boundary vertices

Let `J₁ = {i, …, a, j}` and `J₂ = {j, d, …, k}` be the fans at the two boundary vertices.

* If the web has no interior vertex (GMW Figure 31(a)), it contributes `r₁ ⊗ r₂`.
* If the web has one interior vertex, where the edges `(a, j)`, `(j, d)` and `(a, d)` meet (GMW Figure 31(c)),
  it contributes `K₁₄ K₂₃ (r₁ ⊗ r₂ ⊗ β_I)`, `I = {d, j, a}`, on the two factors `R_aj`, `R_jd` that meet at the
  interior vertex: `cup a j d`.

A `Joint` at `j` is one of these two rules; `Joint.cat` applies it to whole tensor products.
The main lemmas say how `Joint.cat` commutes with the contributions `split` of the webs of `m₁`
(`cat_split_left`, `cat_split_right`) and with another product (`cat_assoc`), if this holds for the factors
that meet (`Joint.Laws`, `Joint.AssocLaw`).
-/

universe u

open scoped TensorProduct

namespace Thimbles.Model

section
variable {R : Type u} [CommRing R]

/-- The contraction of the first two factors, `(φ, ψ, a ⊗ b ⊗ c) ↦ φ a • ψ b • c`. -/
noncomputable def contractTwo (A B C : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] :
    (A →ₗ[R] R) →ₗ[R] (B →ₗ[R] R) →ₗ[R] A ⊗[R] (B ⊗[R] C) →ₗ[R] C :=
  LinearMap.mk₂ R (fun φ ψ => (TensorProduct.lid R C).toLinearMap ∘ₗ
      TensorProduct.map φ ((TensorProduct.lid R C).toLinearMap ∘ₗ ψ.rTensor C))
    (fun φ φ' ψ => by ext; simp [add_smul]) (fun c φ ψ => by ext; simp [mul_smul, smul_comm c])
    (fun φ ψ ψ' => by ext; simp [smul_add, smul_comm (φ _)])
    (fun c φ ψ => by ext; simp [smul_comm c])

lemma contractTwo_tmul {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] (φ : A →ₗ[R] R) (ψ : B →ₗ[R] R) (a : A) (b : B) (c : C) :
    contractTwo A B C φ ψ (a ⊗ₜ (b ⊗ₜ c)) = φ a • ψ b • c := by
  simp [contractTwo, smul_comm (ψ b)]

end

namespace Theory

variable {R : Type u} [CommRing R] {𝕍 : Type} (T : Theory R 𝕍)

/-! ### Working with `R_J = R_ij ⊗ R_(j :: t)` -/

/-- `x ⊗ y ∈ R_J`, `J = i :: j :: t`, for `x ∈ R_ij` and `y ∈ R_(j :: t)`. -/
noncomputable def pcons (i j : 𝕍) (t : List 𝕍) :
    T.space i j →ₗ[R] T.path j t →ₗ[R] T.path i (j :: t) :=
  TensorProduct.mk R (T.space i j) (T.path j t)

/-- `1 ∈ R_{j} = R`. -/
noncomputable def pone (j : 𝕍) : T.path j [] := (1 : R)

/-- `r ⊗ y ↦ (w ↦ r ⊗ y ⊗ w)`. -/
noncomputable def pcons₂ (i m j : 𝕍) (t : List 𝕍) :
    T.space i m ⊗[R] T.space m j →ₗ[R] T.path j t →ₗ[R] T.path i (m :: j :: t) :=
  TensorProduct.lift ((LinearMap.llcomp R _ _ _).flip (T.pcons m j t) ∘ₗ
    LinearMap.llcomp R _ _ _ ∘ₗ T.pcons i m (j :: t))

variable {T} in
@[elab_as_elim]
lemma pcons_induction {i j : 𝕍} {t : List 𝕍} {motive : T.path i (j :: t) → Prop}
    (add : ∀ x y, motive x → motive y → motive (x + y)) (tmul : ∀ x y, motive (T.pcons i j t x y))
    (u : T.path i (j :: t)) : motive u := by
  have key : ∀ u : T.space i j ⊗[R] T.path j t, motive u := by
    intro u
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => exact add x y hx hy
    | tmul v z => exact tmul v z
  exact key u

lemma pcons_ext {i j : 𝕍} {t : List 𝕍} {M : Type*} [AddCommGroup M] [Module R M]
    (φ ψ : T.path i (j :: t) →ₗ[R] M) (h : ∀ x y, φ (T.pcons i j t x y) = ψ (T.pcons i j t x y))
    (u : T.path i (j :: t)) : φ u = ψ u := by
  induction u using pcons_induction with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul x y => exact h x y

lemma pcons_smul_pone (i j : 𝕍) (x : T.space i j) (r : R) :
    T.pcons i j [] x (show R from r) = T.pcons i j [] (r • x) (T.pone j) := by
  have h : (x ⊗ₜ[R] r : T.space i j ⊗[R] R) = (r • x) ⊗ₜ[R] (1 : R) := by
    rw [TensorProduct.smul_tmul, smul_eq_mul, mul_one]
  exact h

/-- `R_{i, j} = R_ij`. -/
lemma exists_pone (i j : 𝕍) (u : T.path i [j]) : ∃ x, u = T.pcons i j [] x (T.pone j) := by
  induction u using pcons_induction with
  | add u u' h h' =>
    obtain ⟨x, rfl⟩ := h
    obtain ⟨x', rfl⟩ := h'
    exact ⟨x + x', by rw [map_add, LinearMap.add_apply]⟩
  | tmul x r => exact ⟨_, T.pcons_smul_pone i j x r⟩

lemma pcons₂_tmul (i m j : 𝕍) (t : List 𝕍) (x : T.space i m) (y : T.space m j) (w : T.path j t) :
    T.pcons₂ i m j t (x ⊗ₜ y) w = T.pcons i m (j :: t) x (T.pcons m j t y w) := rfl

lemma split_head (i m j : 𝕍) (t : List 𝕍) (hn : 0 + 1 < (m :: j :: t).length) (x : T.space i j)
    (w : T.path j t) : T.split i (m :: j :: t) 0 hn (T.pcons i j t x w) =
      T.pcons₂ i m j t (T.con i m j x) w := by
  suffices key : ∀ y : T.space i m ⊗[R] T.space m j,
      TensorProduct.assoc R (T.space i m) (T.space m j) (T.path j t) (y ⊗ₜ w) = T.pcons₂ i m j t y w from
    key _
  intro y
  induction y using TensorProduct.inductionOn with
  | add y y' h h' => rw [TensorProduct.add_tmul, map_add, h, h', map_add]; rfl
  | tmul a b => rfl

lemma split_tail (i j : 𝕍) (t : List 𝕍) (n : ℕ) (hn : n + 1 + 1 < (j :: t).length)
    (hn' : n + 1 < t.length) (x : T.space i j) (y : T.path j (t.eraseIdx n)) :
    T.split i (j :: t) (n + 1) hn (T.pcons i j _ x y) =
      (T.deg i j).negOnePow • T.pcons i j t x (T.split j t n hn' y) :=
  T.split_succ i j t n hn hn' (x ⊗ₜ y)

/-- The identification of the spaces of two equal sequences. -/
noncomputable def pathCast (i : 𝕍) {t t' : List 𝕍} (h : t = t') : T.path i t →ₗ[R] T.path i t' :=
  h ▸ LinearMap.id

lemma pathCast_rfl (i : 𝕍) {t : List 𝕍} (h : t = t) (x : T.path i t) : T.pathCast i h x = x := rfl

lemma pathCast_trans (i : 𝕍) {t t' t'' : List 𝕍} (h : t = t') (h' : t' = t'') (x : T.path i t) :
    T.pathCast i h' (T.pathCast i h x) = T.pathCast i (h.trans h') x := by
  subst h h'; rfl

lemma pathCast_pcons (i j : 𝕍) {t t' : List 𝕍} (h : t = t') (h' : j :: t = j :: t') (x : T.space i j)
    (y : T.path j t) : T.pathCast i h' (T.pcons i j t x y) = T.pcons i j t' x (T.pathCast j h y) := by
  subst h; rfl

/-! ### The factors that meet -/

/-- **The contribution of the interior vertex of GMW Figure 31(c)**: `K₁₄ K₂₃ (r₁ ⊗ r₂ ⊗ β_I)`,
`I = {d, j, a}`, `r₁ ∈ R_aj`, `r₂ ∈ R_jd`, `β_I ∈ R_dj ⊗ R_ja ⊗ R_ad`.  `K₂₃` has degree `-1` and passes
`r₁`, hence the sign. -/
noncomputable def cup (a j d : 𝕍) : T.space a j →ₗ[R] T.space j d →ₗ[R] T.space a d :=
  (T.deg a j).negOnePow • ((contractTwo (T.space d j) (T.space j a) (T.space a d)).flip.compl₁₂
    (T.K a j) (T.K j d)).compr₂ (LinearMap.applyₗ (T.β d j a))

lemma cup_apply (a j d : 𝕍) (x : T.space a j) (y : T.space j d) : T.cup a j d x y =
    (T.deg a j).negOnePow •
      contractTwo (T.space d j) (T.space j a) (T.space a d) (T.K j d y) (T.K a j x) (T.β d j a) := rfl

/-- What a web does with the factors that meet at the vacuum `j` between its two boundary vertices: `R_ij` is
the last factor of the first boundary vertex, `{j} ∪ B` the fan of the second one. -/
structure Joint (j : 𝕍) where
  /-- The position of `B` in the fan at infinity. -/
  s : ℕ
  /-- The part of the fan at infinity after the last vacuum before `j`. -/
  g : List 𝕍 → List 𝕍
  /-- The contribution. -/
  c : ∀ i B, T.space i j →ₗ[R] T.path j B →ₗ[R] T.path i (g B)

/-- **GMW Figure 31(a)**: `r₁ ⊗ r₂`. -/
noncomputable def lowerJoint (j : 𝕍) : T.Joint j where
  s := 1
  g B := j :: B
  c i B := T.pcons i j B

/-- **GMW Figure 31(c)**: `cup` on the two factors that meet. -/
noncomputable def upperJoint (j : 𝕍) : T.Joint j where
  s := 0
  g B := B
  c i B := match B with
    | [] => 0
    | d :: B => ((LinearMap.rTensorHom (T.path d B)).comp (T.cup i j d) :
        T.space i j →ₗ[R] T.space j d ⊗[R] T.path d B →ₗ[R] T.space i d ⊗[R] T.path d B)

lemma lowerJoint_c (j i : 𝕍) (B : List 𝕍) (x : T.space i j) (v : T.path j B) :
    (T.lowerJoint j).c i B x v = T.pcons i j B x v := rfl

lemma upperJoint_c (j i d : 𝕍) (B : List 𝕍) (x : T.space i j) (y : T.space j d) (w : T.path d B) :
    (T.upperJoint j).c i (d :: B) x (T.pcons j d B y w) = T.pcons i d B (T.cup i j d x y) w := rfl

variable {T} {j : 𝕍} (J : T.Joint j)

/-- **The contribution of a whole web**: the factors that do not meet at `j` go to the boundary at infinity. -/
noncomputable def Joint.cat : (i : 𝕍) → (A B : List 𝕍) →
    (T.path i (A ++ [j]) →ₗ[R] T.path j B →ₗ[R] T.path i (A ++ J.g B))
  | i, [], B => (TensorProduct.lift ((LinearMap.lsmul R _).flip ∘ₗ J.c i B) :
      T.space i j ⊗[R] R →ₗ[R] T.path j B →ₗ[R] T.path i (J.g B))
  | i, a :: A, B => (TensorProduct.lift ((LinearMap.llcomp R _ _ _).flip (cat a A B) ∘ₗ
        LinearMap.llcomp R _ _ _ ∘ₗ T.pcons i a (A ++ J.g B)) :
      T.space i a ⊗[R] T.path a (A ++ [j]) →ₗ[R] T.path j B →ₗ[R]
        T.space i a ⊗[R] T.path a (A ++ J.g B))

lemma Joint.cat_nil (i : 𝕍) (B : List 𝕍) (x : T.space i j) (v : T.path j B) :
    J.cat i [] B (T.pcons i j [] x (T.pone j)) v = J.c i B x v := one_smul R _

lemma Joint.cat_cons (i a : 𝕍) (A B : List 𝕍) (x : T.space i a) (u : T.path a (A ++ [j])) (v : T.path j B) :
    J.cat i (a :: A) B (T.pcons i a (A ++ [j]) x u) v = T.pcons i a (A ++ J.g B) x (J.cat a A B u v) := rfl

/-- **The rules for the factors that meet**: how the contribution of a web of `m₂` commutes with the
contributions of the webs of `m₁`.  For the vacua on the circle and `T^{SU(N)}` they are proved in
`ThimblesProd/Laws.lean`. -/
structure Joint.Laws : Prop where
  ne_nil : ∀ B, B ≠ [] → J.g B ≠ []
  length_g : ∀ B, (J.g B).length = J.s + B.length
  /-- The last edge `(i, j)` of the first fan splits at the vacuum `a`. -/
  left : ∀ (i a : 𝕍) (B : List 𝕍) (hn : 0 + 1 < (a :: J.g B).length), B ≠ [] → IsFan T.z i (a :: J.g B) →
    IsFan T.z i [a, j] → IsFan T.z j B → ∀ (x : T.space i j) (v : T.path j B),
      T.split i (a :: J.g B) 0 hn (J.c i B x v) =
        J.cat i [a] B (T.pcons₂ i a j [] (T.con i a j x) (T.pone j)) v
  /-- An edge of the second fan splits. -/
  right : ∀ (i : 𝕍) (B : List 𝕍) (n m : ℕ) (_ : m = J.s + n) (hn : n + 1 < B.length)
    (hm : m + 1 < (J.g B).length) (e : J.g (B.eraseIdx n) = (J.g B).eraseIdx m), IsFan T.z i (J.g B) →
    IsFan T.z i [j] → IsFan T.z j B → ∀ (x : T.space i j) (v : T.path j (B.eraseIdx n)),
      T.split i (J.g B) m hm (T.pathCast i e (J.c i _ x v)) =
        (T.deg i j).negOnePow • J.c i B x (T.split j B n hn v)

/-- `Joint.cat` on `r ⊗ y ⊗ w`, when two factors are given together. -/
lemma Joint.cat_pcons₂ (i a a' : 𝕍) (A B : List 𝕍) (y : T.space i a ⊗[R] T.space a a')
    (u : T.path a' (A ++ [j])) (v : T.path j B) :
    J.cat i (a :: a' :: A) B (T.pcons₂ i a a' (A ++ [j]) y u) v =
      T.pcons₂ i a a' (A ++ J.g B) y (J.cat a' A B u v) := by
  induction y using TensorProduct.inductionOn with
  | add y y' h h' =>
    simp only [map_add, LinearMap.add_apply]
    rw [← h, ← h']
  | tmul a b => rfl

/-- **An edge of the first fan splits**: `n < |A|`, the vacuum that is created lies before `j`. -/
lemma Joint.Laws.cat_split_left (hJ : J.Laws) (n : ℕ) : ∀ (i : 𝕍) (A B : List 𝕍) (_ : n < A.length)
    (_ : B ≠ []) (_ : IsFan T.z i (A ++ J.g B)) (_ : IsFan T.z i (A ++ [j])) (_ : IsFan T.z j B)
    (e₁ : A.eraseIdx n ++ J.g B = (A ++ J.g B).eraseIdx n)
    (e₂ : A.eraseIdx n ++ [j] = (A ++ [j]).eraseIdx n) (h₁ : n + 1 < (A ++ J.g B).length)
    (h₂ : n + 1 < (A ++ [j]).length) (u : T.path i (A.eraseIdx n ++ [j])) (v : T.path j B),
    T.split i (A ++ J.g B) n h₁ (T.pathCast i e₁ (J.cat i (A.eraseIdx n) B u v)) =
      J.cat i A B (T.split i (A ++ [j]) n h₂ (T.pathCast i e₂ u)) v := by
  induction n with
  | zero =>
    intro i A B hA hB hf₁ hf₂ hf₃ e₁ e₂ h₁ h₂ u v
    rcases A with _ | ⟨a, _ | ⟨a', A⟩⟩
    · simp at hA
    · obtain ⟨x, rfl⟩ := T.exists_pone i j u
      refine Eq.trans ?_ (congrArg (fun w => J.cat i [a] B w v) (T.split_head i a j [] h₂ x (T.pone j)).symm)
      refine Eq.trans ?_ (hJ.left i a B h₁ hB hf₁ hf₂ hf₃ x v)
      exact congrArg _ (J.cat_nil i B x v)
    · change T.path i (a' :: (A ++ [j])) at u
      change T.split i (a :: a' :: (A ++ J.g B)) 0 h₁ (J.cat i (a' :: A) B u v) =
        J.cat i (a :: a' :: A) B (T.split i (a :: a' :: (A ++ [j])) 0 h₂ u) v
      refine T.pcons_ext (T.split i (a :: a' :: (A ++ J.g B)) 0 h₁ ∘ₗ (J.cat i (a' :: A) B).flip v)
        ((J.cat i (a :: a' :: A) B).flip v ∘ₗ T.split i (a :: a' :: (A ++ [j])) 0 h₂) (fun x u => ?_) u
      refine (T.split_head i a a' _ h₁ x _).trans ?_
      refine Eq.trans (J.cat_pcons₂ i a a' A B _ u v).symm ?_
      exact congrArg (fun w => J.cat i (a :: a' :: A) B w v) (T.split_head i a a' _ h₂ x u).symm
  | succ n ih =>
    intro i A B hA hB hf₁ hf₂ hf₃ e₁ e₂ h₁ h₂ u v
    rcases A with _ | ⟨a, A⟩
    · simp at hA
    · have h₁' : n + 1 < (A ++ J.g B).length := by simpa using h₁
      have h₂' : n + 1 < (A ++ [j]).length := by simpa using h₂
      have e₁' : A.eraseIdx n ++ J.g B = (A ++ J.g B).eraseIdx n := (List.cons.inj e₁).2
      have e₂' : A.eraseIdx n ++ [j] = (A ++ [j]).eraseIdx n := (List.cons.inj e₂).2
      change T.path i (a :: (A.eraseIdx n ++ [j])) at u
      refine T.pcons_ext (T.split i (a :: (A ++ J.g B)) (n + 1) h₁ ∘ₗ T.pathCast i e₁ ∘ₗ
          (J.cat i (a :: A.eraseIdx n) B).flip v)
        ((J.cat i (a :: A) B).flip v ∘ₗ T.split i (a :: (A ++ [j])) (n + 1) h₂ ∘ₗ T.pathCast i e₂)
        (fun x u => ?_) u
      have h3 := ih a A B (by simpa using hA) hB hf₁.tail hf₂.tail hf₃ e₁' e₂' h₁' h₂' u v
      refine (congrArg _ (T.pathCast_pcons i a e₁' e₁ x _)).trans ?_
      refine (T.split_tail i a _ n h₁ h₁' x _).trans ?_
      refine Eq.trans ?_ (congrArg (fun w => J.cat i (a :: A) B w v)
        ((congrArg _ (T.pathCast_pcons i a e₂' e₂ x u)).trans (T.split_tail i a _ n h₂ h₂' x _)).symm)
      refine Eq.trans ?_ (congrArg (fun φ => φ v) (map_zsmul_unit (J.cat i (a :: A) B) _ _)).symm
      exact congrArg (fun w => (T.deg i a).negOnePow • T.pcons i a (A ++ J.g B) x w) h3

/-- **An edge of the second fan splits**, or the edge that arises from its first edge. -/
lemma Joint.Laws.cat_split_right (hJ : J.Laws) (n : ℕ) (B : List 𝕍) (hn : n + 1 < B.length)
    (hf₃ : IsFan T.z j B) : ∀ (A : List 𝕍) (i : 𝕍) (m : ℕ) (_ : m = A.length + (J.s + n))
    (_ : IsFan T.z i (A ++ J.g B)) (_ : IsFan T.z i (A ++ [j]))
    (e : A ++ J.g (B.eraseIdx n) = (A ++ J.g B).eraseIdx m) (h₁ : m + 1 < (A ++ J.g B).length)
    (u : T.path i (A ++ [j])) (v : T.path j (B.eraseIdx n)),
    T.split i (A ++ J.g B) m h₁ (T.pathCast i e (J.cat i A (B.eraseIdx n) u v)) =
      (T.pathDeg i (A ++ [j])).negOnePow • J.cat i A B u (T.split j B n hn v) := by
  intro A
  induction A with
  | nil =>
    intro i m hm hf₁ hf₂ e h₁ u v
    obtain ⟨x, rfl⟩ := T.exists_pone i j u
    have h3 : T.pathDeg i ([] ++ [j]) = T.deg i j := by simp [pathDeg]
    rw [h3]
    refine Eq.trans ?_ ((hJ.right i B n m (by simpa using hm) hn h₁ e hf₁ hf₂ hf₃ x v).trans ?_)
    · exact congrArg (fun w => T.split i (J.g B) m h₁ (T.pathCast i e w)) (J.cat_nil i _ x v)
    · exact congrArg _ (J.cat_nil i _ x _).symm
  | cons a A ih =>
    intro i m hm hf₁ hf₂ e h₁ u v
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨A.length + (J.s + n), by rw [hm, List.length_cons]; omega⟩
    have h₁' : m + 1 < (A ++ J.g B).length := by simpa using h₁
    have e' : A ++ J.g (B.eraseIdx n) = (A ++ J.g B).eraseIdx m := (List.cons.inj e).2
    change T.path i (a :: (A ++ [j])) at u
    refine T.pcons_ext (T.split i (a :: (A ++ J.g B)) (m + 1) h₁ ∘ₗ T.pathCast i e ∘ₗ
        (J.cat i (a :: A) (B.eraseIdx n)).flip v)
      ((T.pathDeg i (a :: A ++ [j])).negOnePow • (J.cat i (a :: A) B).flip (T.split j B n hn v))
      (fun x u => ?_) u
    have h3 := ih a m (by rw [List.length_cons] at hm; omega) hf₁.tail hf₂.tail e' h₁' u v
    refine (congrArg _ (T.pathCast_pcons i a e' e x _)).trans ?_
    refine (T.split_tail i a _ m h₁ h₁' x _).trans ?_
    refine (congrArg (fun w => (T.deg i a).negOnePow • T.pcons i a (A ++ J.g B) x w) h3).trans ?_
    have h4 : T.pathDeg i (a :: A ++ [j]) = T.deg i a + T.pathDeg a (A ++ [j]) := rfl
    rw [h4, Int.negOnePow_add]
    change _ = ((T.deg i a).negOnePow * (T.pathDeg a (A ++ [j])).negOnePow) •
      T.pcons i a (A ++ J.g B) x (J.cat a A B u (T.split j B n hn v))
    rw [mul_smul]
    exact congrArg _ (map_zsmul_unit (T.pcons i a (A ++ J.g B) x) _ _)

/-! ### Two products -/

/-- **The rule for the associativity**: the joints `J` at `j` and `K` at `k`, with the fan `B ∪ {k}` between them. -/
def Joint.AssocLaw {k : 𝕍} (J : T.Joint j) (K : T.Joint k) : Prop :=
  ∀ (i : 𝕍) (A' B C : List 𝕍) (e : J.g (B ++ [k]) = A' ++ [k]) (e' : A' ++ K.g C = J.g (B ++ K.g C)), C ≠ [] →
    IsFan T.z i (J.g (B ++ K.g C)) → IsFan T.z i [j] → IsFan T.z j (B ++ [k]) → IsFan T.z k C →
    ∀ (x : T.space i j) (v : T.path j (B ++ [k])) (w : T.path k C),
      T.pathCast i e' (K.cat i A' C (T.pathCast i e (J.c i (B ++ [k]) x v)) w) =
        J.c i (B ++ K.g C) x (K.cat j B C v w)

/-- **The product is associative**, if it is for the factors that meet. -/
lemma Joint.cat_assoc {k : 𝕍} (K : T.Joint k) (hJK : J.AssocLaw K) (hg : ∀ B, B ≠ [] → J.g B ≠ [])
    (B C : List 𝕍) (hC : C ≠ []) (hf₃ : IsFan T.z j (B ++ [k])) (hf₄ : IsFan T.z k C) :
    ∀ (A : List 𝕍) (i : 𝕍) (A' : List 𝕍) (e : A ++ J.g (B ++ [k]) = A' ++ [k])
      (e' : A' ++ K.g C = A ++ J.g (B ++ K.g C)) (_ : IsFan T.z i (A ++ J.g (B ++ K.g C)))
      (_ : IsFan T.z i (A ++ [j])) (u : T.path i (A ++ [j])) (v : T.path j (B ++ [k])) (w : T.path k C),
      T.pathCast i e' (K.cat i A' C (T.pathCast i e (J.cat i A (B ++ [k]) u v)) w) =
        J.cat i A (B ++ K.g C) u (K.cat j B C v w) := by
  intro A
  induction A with
  | nil =>
    intro i A' e e' hf₁ hf₂ u v w
    obtain ⟨x, rfl⟩ := T.exists_pone i j u
    refine Eq.trans ?_ ((hJK i A' B C e e' hC hf₁ hf₂ hf₃ hf₄ x v w).trans ?_)
    · exact congrArg (fun z => T.pathCast i e' (K.cat i A' C (T.pathCast i e z) w)) (J.cat_nil i _ x v)
    · exact (J.cat_nil i _ x _).symm
  | cons a A ih =>
    intro i A' e e' hf₁ hf₂ u v w
    rcases A' with _ | ⟨a', A'⟩
    · exfalso
      have h1 := (List.cons.inj e).2
      exact hg (B ++ [k]) (by simp) (List.append_eq_nil_iff.mp h1).2
    · obtain rfl : a = a' := (List.cons.inj e).1
      have h1 : A ++ J.g (B ++ [k]) = A' ++ [k] := (List.cons.inj e).2
      have h2 : A' ++ K.g C = A ++ J.g (B ++ K.g C) := (List.cons.inj e').2
      change T.path i (a :: (A ++ [j])) at u
      refine T.pcons_ext (T.pathCast i e' ∘ₗ (K.cat i (a :: A') C).flip w ∘ₗ T.pathCast i e ∘ₗ
          (J.cat i (a :: A) (B ++ [k])).flip v)
        ((J.cat i (a :: A) (B ++ K.g C)).flip (K.cat j B C v w)) (fun x u => ?_) u
      refine (congrArg (fun z => T.pathCast i e' (K.cat i (a :: A') C z w))
        (T.pathCast_pcons i a h1 e x _)).trans ?_
      refine (T.pathCast_pcons i a h2 e' x _).trans ?_
      exact congrArg (T.pcons i a _ x) (ih a A' h1 h2 hf₁.tail hf₂.tail u v w)

end Theory

end Thimbles.Model
