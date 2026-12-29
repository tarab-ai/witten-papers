-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesModel.Fans

/-!
# Theories and the morphism spaces of the vacuum category
(Gaiotto-Moore-Witten, Sections 4, 4.1, 5.1)

* `WebRep`: a representation of webs, GMW Section 4: modules `R_ij` with a symmetric perfect pairing
  `K_ij : R_ij ⊗ R_ji → ℤ` of degree `-1`.
* `Theory`: weights, a web representation, and an interior amplitude on the cyclic fans of three
  vacua, GMW Section 4.1.
* `path i t = R_J = R_(j₁j₂) ⊗ R_(j₂j₃) ⊗ …` for `J = i :: t`, GMW (5.1).
* `HopTerm i j p`: the part of degree `p` of `Hop(i, j) = ⊕_J R_J`, the sum over the half-plane fans
  `J = {i, …, j}`, GMW (5.2)-(5.5).
Everything is defined over a commutative ring `R`; GMW work over `ℤ`.

* `con i m j : R_ij → R_im ⊗ R_mj`: contraction with the interior amplitude, `r ↦ K_ij (r, β_(imj))`.
* `split i t n`: this contraction applied to one tensor factor.
* `hopD`: the differential `m₁`.

**What is taken over as a definition.**  In GMW `m₁ = ρ_β(t_H)`, a sum over the taut half-plane webs
with one boundary vertex.  Here `m₁` is defined as the sum over the webs of their Figure 31(b): a
boundary vertex with a half-plane fan, one edge of which splits at one interior vertex; the
interior vertex carries the cyclic fan `{i, m, j}`.  That these are all the taut webs that
contribute is the statement of GMW, Section 4.6.1; for the vacua on the circle it is proved in
`ThimblesModel/Webs.lean` (`HWeb.taut_classification`, `HWeb.taut_web_iff`).  The contribution of one such web is
`split`, a definition, with the signs of the Koszul rule.
-/

universe u

open scoped TensorProduct

namespace Thimbles.Model

section maps
variable {R : Type u} [CommRing R]

/-- The cyclic permutation `A ⊗ B ⊗ C → B ⊗ C ⊗ A`, without a sign. -/
noncomputable def rot (A B C : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] : A ⊗[R] (B ⊗[R] C) →ₗ[R] B ⊗[R] (C ⊗[R] A) :=
  (TensorProduct.assoc R B C A).toLinearMap ∘ₗ (TensorProduct.comm R A (B ⊗[R] C)).toLinearMap

/-- The contraction of the last factor, `(φ, a ⊗ b ⊗ c) ↦ φ c • a ⊗ b`. -/
noncomputable def contractLast (A B C : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] :
    (C →ₗ[R] R) →ₗ[R] A ⊗[R] (B ⊗[R] C) →ₗ[R] A ⊗[R] B where
  toFun φ := ((TensorProduct.rid R B).toLinearMap ∘ₗ φ.lTensor B).lTensor A
  map_add' φ ψ := by
    rw [LinearMap.lTensor_add, LinearMap.comp_add, LinearMap.lTensor_add]
  map_smul' a φ := by
    rw [LinearMap.lTensor_smul, LinearMap.comp_smul, LinearMap.lTensor_smul, RingHom.id_apply]

lemma contractLast_tmul {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] (φ : C →ₗ[R] R) (a : A) (b : B) (c : C) :
    contractLast A B C φ (a ⊗ₜ (b ⊗ₜ c)) = φ c • (a ⊗ₜ[R] b) := by
  simp [contractLast]

lemma contractLast_units {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] (κ : ℤˣ) (φ : C →ₗ[R] R) (t : A ⊗[R] (B ⊗[R] C)) :
    contractLast A B C (κ • φ) t = κ • contractLast A B C φ t := by
  rcases Int.units_eq_one_or κ with rfl | rfl
  · rw [one_smul, one_smul]
  · have h : ((-1 : ℤˣ) • φ) = (-1 : R) • φ := by
      ext x; simp
    rw [h, map_smul, LinearMap.smul_apply, Units.neg_smul, one_smul, neg_one_smul]

lemma rot_tmul {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] (a : A) (b : B) (c : C) :
    rot (R := R) A B C (a ⊗ₜ (b ⊗ₜ c)) = b ⊗ₜ (c ⊗ₜ a) := by
  simp [rot]


end maps

/-- A **representation of webs** (GMW, Section 4).  The graded groups `R_ij` of GMW are here
concentrated in one degree `deg i j`, which is the case in both families of examples.
The values for `i = j` have no meaning. -/
structure WebRep (R : Type u) [CommRing R] (𝕍 : Type) where
  /-- The group `R_ij`. -/
  space : 𝕍 → 𝕍 → ModuleCat.{u} R
  /-- The degree of `R_ij`. -/
  deg : 𝕍 → 𝕍 → ℤ
  /-- The pairing `K_ij : R_ij ⊗ R_ji → ℤ`. -/
  K : ∀ i j, space i j →ₗ[R] space j i →ₗ[R] R
  /-- `K` has degree `-1`. -/
  deg_add : ∀ i j, i ≠ j → deg i j + deg j i = 1
  /-- `K` is symmetric, GMW (4.2). -/
  K_symm : ∀ i j, i ≠ j → ∀ x y, K i j x y = K j i y x
  /-- `K` is perfect. -/
  K_perfect : ∀ i j, i ≠ j → (K i j).IsPerfPair

/-- A **Theory** (GMW, Section 4.1): vacuum weights, a web representation, and an interior
amplitude `β`.  Here `β` has components only on the cyclic fans of three vacua, where `R_I` has
degree `2`; in both families of examples the other `R_I` have a degree `≠ 2`
(`cyclicFan_deg_eq_two_iff`).
`β_(ijk) ∈ R_ij ⊗ R_jk ⊗ R_ki` does not depend on where the cyclic sequence starts, up to the
isomorphism GMW (4.4) with its Koszul sign.
(The `L_∞` equation (4.15) of GMW is not a field; the consequence that is needed, `d ∘ d = 0`,
is proved for the examples in `ThimblesModel/Square.lean`.) -/
structure Theory (R : Type u) [CommRing R] (𝕍 : Type) extends WebRep R 𝕍 where
  /-- The vacuum weights. -/
  z : 𝕍 → ℂ
  z_injective : Function.Injective z
  /-- The interior amplitude. -/
  β : ∀ i j k, space i j ⊗[R] (space j k ⊗[R] space k i)
  /-- `β` is an element of degree `2`. -/
  deg_β : ∀ i j k, IsCyclicFan z i j k → deg i j + deg j k + deg k i = 2
  /-- Cyclic symmetry, GMW (4.4). -/
  β_rot : ∀ i j k, IsCyclicFan z i j k →
    β j k i = (deg i j * (deg j k + deg k i)).negOnePow • rot _ _ _ (β i j k)

namespace Theory

variable {R : Type u} [CommRing R] {𝕍 : Type} (T : Theory R 𝕍)

/-- `R_J = R_(j₁j₂) ⊗ (R_(j₂j₃) ⊗ (… ⊗ ℤ))` for `J = i :: t`, GMW (5.1); and `R_{i} = ℤ`, GMW (5.4). -/
noncomputable def path : 𝕍 → List 𝕍 → ModuleCat.{u} R
  | _, [] => ModuleCat.of R R
  | i, j :: t => ModuleCat.of R (T.space i j ⊗[R] path j t)

/-- The degree of `R_J`, `J = i :: t`. -/
def pathDeg : 𝕍 → List 𝕍 → ℤ
  | _, [] => 0
  | i, j :: t => T.deg i j + pathDeg j t

/-- **Contraction with the interior amplitude**, `R_ij → R_im ⊗ R_mj`:
`r ↦ K_ij (r ⊗ β_(i,m,j))`, `β_(i,m,j) ∈ R_im ⊗ R_mj ⊗ R_ji`.  The factor in `R_ji` has to pass
`R_im ⊗ R_mj` before it meets `r`; this gives the Koszul sign. -/
noncomputable def con (i m j : 𝕍) : T.space i j →ₗ[R] T.space i m ⊗[R] T.space m j :=
  (T.deg j i * (T.deg i m + T.deg m j)).negOnePow •
    (LinearMap.applyₗ (T.β i m j) ∘ₗ contractLast (T.space i m) (T.space m j) (T.space j i) ∘ₗ
      T.K i j)

/-- **The contribution of one web of Figure 31(b)** of GMW.  The boundary vertex has the fan
`i :: t.eraseIdx n`, the fan at infinity is `i :: t`; the edge between the neighbours of the
interior vacuum `t[n]` splits at an interior vertex.  `K` has degree `-1` and has to pass the
factors on its left, hence the sign in the second line. -/
noncomputable def split : (i : 𝕍) → (t : List 𝕍) → (n : ℕ) → n + 1 < t.length →
    (T.path i (t.eraseIdx n) →ₗ[R] T.path i t)
  | i, m :: j :: t, 0, _ =>
      ((TensorProduct.assoc R (T.space i m) (T.space m j) (T.path j t)).toLinearMap ∘ₗ
        (T.con i m j).rTensor (T.path j t) :
        T.space i j ⊗[R] T.path j t →ₗ[R] T.space i m ⊗[R] (T.space m j ⊗[R] T.path j t))
  | i, j :: t, n + 1, hn =>
      ((T.deg i j).negOnePow • (split j t n (by simpa using hn)).lTensor (T.space i j) :
        T.space i j ⊗[R] T.path j (t.eraseIdx n) →ₗ[R] T.space i j ⊗[R] T.path j t)
  | _, [], _, hn => absurd hn (by simp)
  | _, [_], 0, hn => absurd hn (by simp)

lemma split_zero (i m j : 𝕍) (t : List 𝕍) (hn : 0 + 1 < (m :: j :: t).length)
    (y : T.space i j ⊗[R] T.path j t) : T.split i (m :: j :: t) 0 hn y =
      TensorProduct.assoc R (T.space i m) (T.space m j) (T.path j t)
        ((T.con i m j).rTensor (T.path j t) y) := rfl

lemma split_succ (i j : 𝕍) (t : List 𝕍) (n : ℕ) (hn : n + 1 + 1 < (j :: t).length)
    (hn' : n + 1 < t.length) (y : T.space i j ⊗[R] T.path j (t.eraseIdx n)) :
    T.split i (j :: t) (n + 1) hn y =
      (T.deg i j).negOnePow • (T.split j t n hn').lTensor (T.space i j) y := by
  rcases t with _ | ⟨k, t⟩
  · simp at hn'
  · rfl

/-- The half-plane fans `J = i :: t` from `i` to `j` with `R_J` of degree `p`. -/
abbrev FanIdx (i j : 𝕍) (p : ℤ) : Type :=
  {t : List 𝕍 // IsFan T.z i t ∧ last i t = j ∧ T.pathDeg i t = p}

/-- **`Hop(i, j)` in degree `p`**, GMW (5.2)-(5.5): the sum of the `R_J` over the half-plane fans
`J = {i, …, j}` with `R_J` of degree `p`.  (There are finitely many fans, so the product is the
direct sum: `finite_fanIdx`.) -/
abbrev HopTerm (i j : 𝕍) (p : ℤ) : Type u := (t : T.FanIdx i j p) → T.path i t.1

lemma pathDeg_eraseIdx (i : 𝕍) (t : List 𝕍) (h : IsFan T.z i t) {n : ℕ} (hn : n + 1 < t.length) :
    T.pathDeg i (t.eraseIdx n) + 1 = T.pathDeg i t := by
  induction n generalizing i t with
  | zero =>
    match t, hn with
    | m :: j :: t', _ =>
      have h1 := T.deg_β i m j h.cyclic
      have h2 := T.deg_add i j h.erase_first.ne
      simp only [List.eraseIdx_cons_zero, pathDeg]
      omega
  | succ n ih =>
    match t, hn with
    | m :: t', hn =>
      have := ih m t' h.tail (by simpa using hn)
      simp only [List.eraseIdx_cons_succ, pathDeg]
      omega

variable {T} in
/-- Remove the `n`-th interior vacuum. -/
abbrev FanIdx.erase {i j : 𝕍} {p q : ℤ} (hpq : p + 1 = q) (t : T.FanIdx i j q) (n : ℕ)
    (hn : n + 1 < t.1.length) : T.FanIdx i j p :=
  ⟨t.1.eraseIdx n, t.2.1.eraseIdx hn, (last_eraseIdx i t.1 hn).trans t.2.2.1, by
    have := T.pathDeg_eraseIdx i t.1 t.2.1 hn
    have := t.2.2.2
    omega⟩

/-- **The differential `m₁` of `Hop(i, j)`.**  Its component in `R_J`, `J = i :: t`, is the sum over
the interior vacua `m = t[n]` of `J` of the web of Figure 31(b) in which `m` is created. -/
noncomputable def hopD (i j : 𝕍) (p q : ℤ) (hpq : p + 1 = q) :
    T.HopTerm i j p →ₗ[R] T.HopTerm i j q :=
  LinearMap.pi fun t => ∑ n : Fin (t.1.length - 1),
    T.split i t.1 n (by omega) ∘ₗ LinearMap.proj (t.erase hpq n (by omega))

end Theory

end Thimbles.Model
