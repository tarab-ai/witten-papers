-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProj.Cohomology
import ThimblesProj.Presentation
import ThimblesProj.Sheaves

/-!
# Theorem 2 of the paper, summary

* `theorem2_graded`: for graded modules over `R[x_1, …, x_N]`, without hypotheses;
* `SerreData.theorem2`: in an abelian category with a `SerreData`, for example (by Serre's theorem,
  which is a hypothesis here) the sheaves on `ℙ^(N-1)_R`.
-/

universe u v w w' u'

open Thimbles CategoryTheory

namespace ThimblesProj

variable {R : Type u} [CommRing R] {N : ℕ}

/-- There is a finest chain from `x` to `y` if and only if `x = y`, or the first lower vacuum after
`x` is not above the last lower vacuum before `y`. -/
lemma nonempty_path_iff (x y : Vac N) : Nonempty (Path x y) ↔ x = y ∨ x.s ≤ y.e := by
  constructor
  · rintro ⟨π⟩
    cases π with
    | step _ _ m h => exact Or.inr (by omega)
    | one => exact Or.inl rfl
  · rintro (rfl | h)
    · exact ⟨Path.refl x⟩
    · exact ⟨.step x y (y.e - x.s) (by omega)⟩

lemma path_antisymm {x y : Vac N} (π : Path x y) (π' : Path y x) : x = y := by
  rcases (nonempty_path_iff x y).mp ⟨π⟩ with h | h
  · exact h
  rcases (nonempty_path_iff y x).mp ⟨π'⟩ with h' | h'
  · exact h'.symm
  have h1 := x.e_add_g
  have h2 := y.e_add_g
  cases x with
  | lo j hj =>
    cases y with
    | lo i hi =>
      simp only [Vac.s, Vac.e] at h h'
      obtain rfl : j = i := by omega
      rfl
    | up k h1 h2 => simp only [Vac.s, Vac.e] at h h'; omega
  | up k h1 h2 =>
    cases y <;> simp only [Vac.s, Vac.e] at h h' <;> omega

/-- **Homomorphisms go in one direction only.** -/
theorem hom_opposite {x y : Vac N} (hxy : x ≠ y) (φ : E R x ⟶ E R y) (hφ : φ ≠ 0)
    (ψ : E R y ⟶ E R x) : ψ = 0 := by
  have h1 : Nonempty (Path x y) := by
    by_contra h
    exact hφ (hom_eq_zero (not_nonempty_iff.mp h) φ)
  refine hom_eq_zero ⟨fun π' => ?_⟩ ψ
  exact hxy (path_antisymm h1.some π')

lemma nil_scalar (u : LamN R N []) : ∃ r : R, u = r • (nilE R N).symm 1 :=
  ⟨nilE R N u, by rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]⟩

/-- **`End(E_x) = R`.** -/
theorem end_scalar (x : Vac N) (φ : E R x ⟶ E R x) : ∃! r : R, φ = r • 𝟙 (E R x) := by
  have h1 : ∀ φ : E R x ⟶ E R x, ∃ r : R, φ = r • 𝟙 (E R x) := by
    intro φ
    have h2 : (Phi R N).map ((Phi_fullyFaithful R N).preimage φ) = φ :=
      (Phi_fullyFaithful R N).map_preimage φ
    have h3 : ∃ r : R, (Phi_fullyFaithful R N).preimage φ = r • 𝟙 (Thim.mk (R := R) x) := by
      rcases exists_cls ((Phi_fullyFaithful R N).preimage φ) with h | ⟨π, u, h⟩
      · exact ⟨0, by rw [h, zero_smul]⟩
      · obtain rfl : π = Path.refl x := Subsingleton.elim _ _
        have h4 : ∃ r : R, u = r • unitL R x := by
          cases x with
          | lo j hj => exact nil_scalar u
          | up k hk1 hk2 => exact nil_scalar u
        obtain ⟨r, hr⟩ := h4
        exact ⟨r, by rw [h, hr, map_smul]; rfl⟩
    obtain ⟨r, hr⟩ := h3
    exact ⟨r, by rw [← h2, hr, (Phi R N).map_smul, (Phi R N).map_id]; rfl⟩
  have hl : (Path.refl x).lst = [] := by cases x <;> rfl
  obtain ⟨-, ⟨e⟩⟩ := hom_scalar (R := R) (Path.refl x) hl
  obtain ⟨r, hr⟩ := h1 φ
  refine ⟨r, hr, fun r' hr' => ?_⟩
  obtain ⟨r₁, h2⟩ := h1 (e 1)
  obtain ⟨s, h3⟩ := e.surjective (𝟙 (E R x))
  have h4 : e s = s • e 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  have h5 : r₁ * s = 1 := e.injective (by
    rw [← smul_eq_mul, map_smul, h3]; exact h2.symm)
  have h6 : r' * s = r * s := e.injective (by
    rw [← smul_eq_mul, ← smul_eq_mul, map_smul, map_smul, h3]; exact hr'.symm.trans hr)
  calc r' = r' * s * r₁ := by rw [mul_assoc, mul_comm s, h5, mul_one]
    _ = r := by rw [h6, mul_assoc, mul_comm s, h5, mul_one]

/-- **Theorem 2 for graded modules**, over any commutative ring `R` and for every `N`, without
hypotheses.  `B` is the algebra of the homomorphisms of degree `0` between the graded modules `E_x`,
`E_j = S(j)`, `E_(N-k) = ker(S(k) ⊗ ⋀^(N-2k) → S(k+1) ⊗ ⋀^(N-2k-1))`; the isomorphism is `Φ`; all
these homomorphism modules are free; they go in one direction only, and `End(E_x) = R`. -/
theorem theorem2_graded (R : Type u) [CommRing R] (N : ℕ) :
    (∃ e : BAlg R N ≃ₐ[R] HomAlg R N, ∀ f x y, e f x y = (Phi R N).map (f x y)) ∧
    (∀ x y : Vac N, Module.Free R (E R x ⟶ E R y)) ∧
    (∀ x y : Vac N, x ≠ y → ∀ φ : E R x ⟶ E R y, φ ≠ 0 → ∀ ψ : E R y ⟶ E R x, ψ = 0) ∧
    (∀ (x : Vac N) (φ : E R x ⟶ E R x), ∃! r : R, φ = r • 𝟙 (E R x)) :=
  ⟨⟨algEquiv R N, fun _ _ _ => rfl⟩, fun x y => hom_free x y, fun _ _ => hom_opposite, end_scalar⟩

/-- **Theorem 2 in an abelian category with a `SerreData`** (hypothesis `D`: a sheafification functor
`T`, and Serre's theorem for the line bundles `O(d)`):

* `B` is the algebra of the homomorphisms between the objects `T E_x`, the isomorphism is `T ∘ Φ`;
* there are no higher Ext groups between them;
* every triangulated subcategory of the derived category that contains the `T E_x` contains all
  line bundles `T O(d)`; so the `T E_x` generate whatever is generated by the line bundles. -/
theorem SerreData.theorem2 {𝒜 : Type v} [Category.{w} 𝒜] [Abelian 𝒜] [Linear R 𝒜]
    [HasExt.{w'} 𝒜] [HasDerivedCategory.{u'} 𝒜] (hN : N ≠ 0) (D : SerreData R N 𝒜) :
    (∃ e : BAlg R N ≃ₐ[R] Tot fun x : Vac N => D.T.obj (E R x),
      ∀ f x y, e f x y = D.T.map ((Phi R N).map (f x y))) ∧
    (∀ (x y : Vac N) (n : ℕ), n ≠ 0 →
      ∀ α : Abelian.Ext (D.T.obj (E R x)) (D.T.obj (E R y)) n, α = 0) ∧
    (∀ K : ObjectProperty (DerivedCategory 𝒜),
      Sheafification.Generates (fun d : ℤ => D.lineD d) K →
        Sheafification.Generates (fun x : Vac N => D.ED x) K) :=
  ⟨⟨D.algEquiv, fun _ _ _ => rfl⟩, fun x y n hn α => D.ext_eq_zero x y n hn α,
    fun K h => (D.generates_iff hN K).mpr h⟩

end ThimblesProj
