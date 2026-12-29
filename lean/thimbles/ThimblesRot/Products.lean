-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesRot.Edges
import ThimblesRot.ObjectRotation

/-!
# The category of thimbles of `T^N`

* `hopM_degree`: the degrees for the negative half-plane.
* `fuse_generator`: the product of the generators of `k-1 → F_k` and `F_k → k` is the generator of `k-1 → k`.
* `ThimbleData κ C hθ`: thimbles `T_i` in a triangulated category `C` with `Hom(T_i, T_j[n]) = Hⁿ(Hop(i, j))`.
* `ThimbleData.coll`: they form a `ThimbleCollection`.  So the hypotheses of `rotation_pow_thimble` follow from
  the computation of the complexes `Hop(i, j)`.
-/

universe v u w

open CategoryTheory Pretriangulated Limits
open scoped TensorProduct ZeroObject
open Thimbles.Model

namespace Thimbles.Rot

section tables
variable {N : ℕ} {θ : ℝ} {i m j : Fin N}

/-- **Degrees, negative half-plane.**  The non-zero cohomology of `Hop⁻(j, i)` is `R` in degree `1` if `i` is an upper
vacuum and `i ≠ j`, otherwise in degree `0`. -/
theorem hopM_degree (R : Type u) [CommRing R] [Nontrivial R] (hθ : SmallAngle θ N)
    (h : pos j = pos i + 1 ∨ (¬ Even (pos i) ∧ pos j = pos i + 2)) :
    Nonempty (HopM R hθ j i ≅ (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ)
      (if Lower i then 0 else 1)).obj (ModuleCat.of R R)) := by
  have hlt : pos i < pos j := by omega
  have hdeg : cdeg j i = if Lower i then 0 else 1 := by
    have h1 := i.2
    have h2 := j.2
    have hi := pos_cases i
    have hj := pos_cases j
    unfold cdeg
    by_cases hl : Lower i <;> simp only [hl, ite_true, ite_false] <;> unfold Lower at hl <;> split_ifs <;> omega
  have C := (lineM R hθ).hopCube (tNM_squareZero R hθ) (i := j) (j := i) (neg_lt_neg (Nat.cast_lt.mpr hlt))
  have h1 : ¬ (HopM R hθ j i).Acyclic := (hopM_iff R hθ i j).mpr (Or.inr h)
  have h2 : ¬ ((lineM R hθ).between j i).Nonempty := fun h' => h1 (C.acyclic h')
  rw [← hdeg]
  exact C.single (Finset.not_nonempty_iff_eq_empty.mp h2)

/-- **The product `k-1 → F_k → k`.**  The vacuum `F_k` does not lie on the positive side, so the product is the
contraction with the interior amplitude; it sends the generators to the generator. -/
theorem fuse_generator (R : Type u) [CommRing R] (hθ : SmallAngle θ N) (he : Even (pos i)) (h1 : pos m = pos i + 1)
    (h2 : pos j = pos i + 2) (x y : R) :
    ¬ IsFan (tN R θ N).z i [m, j] ∧ (tN R θ N).fuse i m j (x ⊗ₜ[R] y : R ⊗[R] R) = x * y := by
  have hl : ¬ Lower m := by
    rw [lower_iff_even, h1, Nat.even_add_one, not_not]; exact he
  have h3 : pos i < pos m := by omega
  have h4 : pos m < pos j := by omega
  exact ⟨fun h => hl ((isFan_middle (R := R) hθ h3 h4).mp h), fuse_tN θ
    (isCyclicFan_neg.mp (isNegFan_iff.mp ((isNegFan_middle (R := R) hθ h3 h4).mpr hl)).cyclic) x y⟩

/-- **The product `F_k → k → F_(k+1)` is `0`**: there is no morphism `F_k → F_(k+1)`. -/
theorem hop_upper_upper (R : Type u) [CommRing R] [Nontrivial R] (hθ : SmallAngle θ N) (ho : ¬ Even (pos i))
    (h2 : pos j = pos i + 2) : (HopN R hθ i j).Acyclic := by
  by_contra h
  rcases (hopP_iff R hθ i j).mp h with h | h | ⟨h, _⟩
  · omega
  · omega
  · exact ho h

end tables

section shifts
variable {κ : Type w} [Field κ] {C : Type u} [Category.{v} C] [Preadditive C] [Linear κ C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]

omit [∀ n : ℤ, (shiftFunctor C n).Additive] [Linear κ C] [Preadditive C] in
/-- Every morphism `X[a] → Y[b]` is a shifted morphism `X → Y[b - a]`. -/
lemma exists_unshift (X Y : C) {a b n : ℤ} (h : n + a = b) (f : X⟦a⟧ ⟶ Y⟦b⟧) :
    ∃ f₀ : X ⟶ Y⟦n⟧, f = f₀⟦a⟧' ≫ ((shiftFunctorAdd' C n a b h).inv.app Y) := by
  obtain ⟨f₀, hf⟩ := (shiftFunctor C a).map_surjective (f ≫ (shiftFunctorAdd' C n a b h).hom.app Y)
  refine ⟨f₀, ?_⟩
  rw [hf, Category.assoc, Iso.hom_inv_id_app]
  exact (Category.comp_id f).symm

omit [Linear κ C] in
/-- Compositions of shifted morphisms. -/
lemma comp_unshift (X Y Z : C) {a b c n n' : ℤ} (h : n + a = b) (h' : n' + b = c) (f : X ⟶ Y⟦n⟧) (g : Y ⟶ Z⟦n'⟧)
    (h0 : (f⟦a⟧' ≫ (shiftFunctorAdd' C n a b h).inv.app Y) ≫ g⟦b⟧' ≫ (shiftFunctorAdd' C n' b c h').inv.app Z = 0) :
    f ≫ g⟦n⟧' = 0 := by
  have h1 : (shiftFunctorAdd' C n a b h).inv.app Y ≫ g⟦b⟧' =
      (g⟦n⟧')⟦a⟧' ≫ (shiftFunctorAdd' C n a b h).inv.app (Z⟦n'⟧) :=
    ((shiftFunctorAdd' C n a b h).inv.naturality g).symm
  have h2 : (f ≫ g⟦n⟧')⟦a⟧' ≫ ((shiftFunctorAdd' C n a b h).inv.app (Z⟦n'⟧) ≫
      (shiftFunctorAdd' C n' b c h').inv.app Z) = 0 := by
    rw [Functor.map_comp, Category.assoc, ← h0, Category.assoc, ← Category.assoc (((shiftFunctor C n).map g)⟦a⟧'),
      ← h1, Category.assoc]
  have h3 : (f ≫ g⟦n⟧')⟦a⟧' = 0 := by
    rw [← cancel_mono ((shiftFunctorAdd' C n a b h).inv.app (Z⟦n'⟧) ≫ (shiftFunctorAdd' C n' b c h').inv.app Z), h2,
      zero_comp]
  exact (shiftFunctor C a).map_injective (by rw [h3, Functor.map_zero])

variable [∀ n : ℤ, (shiftFunctor C n).Linear κ]

/-- A line of morphisms `X → Y[n]` gives a line of morphisms `X[a] → Y[a + n]`. -/
lemma exists_gen_shift (X Y : C) {a b n : ℤ} (h : n + a = b) (hg : ∃ f : X ⟶ Y⟦n⟧, Gen κ f) :
    ∃ f : X⟦a⟧ ⟶ Y⟦b⟧, Gen κ f := by
  obtain ⟨f, hf, hf'⟩ := hg
  refine ⟨f⟦a⟧' ≫ (shiftFunctorAdd' C n a b h).inv.app Y, fun h0 => hf ?_, fun g => ?_⟩
  · refine (shiftFunctor C a).map_injective ?_
    rw [Functor.map_zero, ← cancel_mono ((shiftFunctorAdd' C n a b h).inv.app Y), h0, zero_comp]
  · obtain ⟨g₀, hg⟩ := exists_unshift X Y h g
    obtain ⟨c, rfl⟩ := hf' g₀
    exact ⟨c, by rw [hg, Functor.map_smul, Linear.smul_comp]⟩

end shifts

variable {κ : Type w} [Field κ] {C : Type u} [Category.{v} C] [Preadditive C] [Linear κ C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {N : ℕ} {θ : ℝ}

/-- **The branes of `T^N` over a field `κ`**: a triangulated category `C`, generated by thimbles `T_i` with
`Hom(T_i, T_j[n]) = Hⁿ(Hop(i, j))`.  `comp` is GMW (5.55)-(5.58) in the only case that is used: if the three
complexes `Hop(i, m) = R_im`, `Hop(m, j) = R_mj`, `Hop(i, j) = R_ij` consist of one term, and `m` is not on the positive side of
`i, j`, the product is the contraction `fuse`. -/
structure ThimbleData (κ : Type w) [Field κ] (C : Type u) [Category.{v} C] [Preadditive C] [Linear κ C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {N : ℕ} {θ : ℝ} (hθ : SmallAngle θ N) where
  T : Fin N → C
  hom : ∀ i j (n : ℤ), (T i ⟶ (T j)⟦n⟧) ≃ₗ[κ] ((HopN κ hθ i j).homology n)
  comp : ∀ i m j, (∀ v, ¬ Between i m v) → (∀ v, ¬ Between m j v) → (∀ v, ¬ Between i j v) →
    ¬ IsFan (tN κ θ N).z i [m, j] →
    (∀ x y : κ, x ≠ 0 → y ≠ 0 → (tN κ θ N).fuse i m j (x ⊗ₜ[κ] y : κ ⊗[κ] κ) ≠ (0 : κ)) →
    ∀ (n n' : ℤ) (f : T i ⟶ (T m)⟦n⟧) (g : T m ⟶ (T j)⟦n'⟧), f ≠ 0 → g ≠ 0 → f ≫ g⟦n⟧' ≠ 0
  generates : ∀ P : C → Prop, (∀ X Y, Nonempty (X ≅ Y) → P X → P Y) → (∀ X (n : ℤ), P X → P (X⟦n⟧)) →
    (∀ T ∈ distTriang C, P T.obj₁ → P T.obj₃ → P T.obj₂) → (∀ X Y, Nonempty (Retract X Y) → P Y → P X) →
    (∀ i, P (T i)) → ∀ X, P X

namespace ThimbleData

variable {hθ : SmallAngle θ N} (D : ThimbleData κ C hθ)

/-- `Hom(T_i, T_j[n]) = 0` for the pairs that are not in the table. -/
lemma hom_zero {i j : Fin N} (h : ¬ Adj (pos i) (pos j)) {n : ℤ} (f : D.T i ⟶ (D.T j)⟦n⟧) : f = 0 := by
  have h1 : (HopN κ hθ i j).Acyclic := by by_contra h2; exact h ((hopP_iff κ hθ i j).mp h2)
  have h2 := ModuleCat.subsingleton_of_isZero ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (h1 n))
  exact (D.hom i j n).injective (Subsingleton.elim _ _)

/-- The degree of the non-zero morphisms. -/
def deg (i j : Fin N) : ℤ := if Lower i ∧ i ≠ j then 1 else 0

lemma hom_zero_deg {i j : Fin N} (h : Adj (pos i) (pos j)) {n : ℤ} (hn : n ≠ deg i j) (f : D.T i ⟶ (D.T j)⟦n⟧) :
    f = 0 := by
  obtain ⟨e⟩ := hopP_degree κ hθ h
  have h1 : IsZero ((HopN κ hθ i j).homology n) := by
    refine IsZero.of_iso ?_ ((HomologicalComplex.homologyFunctor _ _ n).mapIso e)
    exact HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) (deg i j) (ModuleCat.of κ κ) n hn
  have h2 := ModuleCat.subsingleton_of_isZero h1
  exact (D.hom i j n).injective (Subsingleton.elim _ _)

lemma exists_gen {i j : Fin N} (h : Adj (pos i) (pos j)) : ∃ f : D.T i ⟶ (D.T j)⟦deg i j⟧, Gen κ f := by
  obtain ⟨e⟩ := hopP_degree κ hθ h
  let e1 : (HopN κ hθ i j).homology (deg i j) ≅ ModuleCat.of κ κ :=
    (HomologicalComplex.homologyFunctor _ _ (deg i j)).mapIso e ≪≫ HomologicalComplex.singleObjHomologySelfIso _ _ _
  let e2 : (D.T i ⟶ (D.T j)⟦deg i j⟧) ≃ₗ[κ] κ := (D.hom i j _).trans e1.toLinearEquiv
  refine ⟨e2.symm 1, fun h0 => one_ne_zero (α := κ) ?_, fun f => ⟨e2 f, ?_⟩⟩
  · rw [← e2.apply_symm_apply 1, h0, map_zero]
  · rw [← map_smul, smul_eq_mul, mul_one, e2.symm_apply_apply]

/-! ### The objects `Q q` -/

variable [NeZero N]

/-- The vacuum at the place `q`. -/
noncomputable def vq (N : ℕ) [NeZero N] (q : ℕ) : Fin N :=
  vacAt ⟨min q (N - 1), by have := NeZero.pos N; omega⟩

omit κ C [Field κ] [Category C] [Preadditive C] [Linear κ C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
lemma pos_vq {q : ℕ} (hq : q < N) : pos (vq N q) = q := by
  unfold vq
  rw [pos_vacAt]
  simp only
  omega

/-- The shift of the place `q`: `Q (2 k) = T_k[k]`, `Q (2 k - 1) = T_{F_k}[k]`. -/
def sh (q : ℕ) : ℤ := ((q + 1) / 2 : ℕ)

omit κ C [Field κ] [Category C] [Preadditive C] [Linear κ C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
lemma sh_eq {p q : ℕ} (hp : p < N) (hq : q < N) (h : Adj p q) : deg (vq N p) (vq N q) + sh p = sh q := by
  have hpq : vq N p = vq N q ↔ p = q := by
    rw [← pos_injective.eq_iff, pos_vq hp, pos_vq hq]
  have hl : Lower (vq N p) ↔ Even p := by rw [lower_iff_even, pos_vq hp]
  unfold deg sh
  rw [if_congr (and_congr hl (not_congr hpq)) rfl rfl]
  rcases h with h | h | ⟨h1, h⟩
  · subst h; simp
  · subst h
    by_cases h2 : Even p
    · rw [ite_eq_left ⟨h2, by omega⟩]
      obtain ⟨r, hr⟩ := h2
      omega
    · rw [ite_eq_right fun h => h2 h.1]
      rw [Nat.not_even_iff_odd] at h2
      obtain ⟨r, hr⟩ := h2
      omega
  · subst h
    rw [ite_eq_left ⟨h1, by omega⟩]
    obtain ⟨r, hr⟩ := h1
    omega

variable [∀ n : ℤ, (shiftFunctor C n).Linear κ]

/-- The shifted thimble at the place `q`. -/
noncomputable def Q (q : ℕ) : C := (D.T (vq N q))⟦sh q⟧

lemma exists_genQ {p q : ℕ} (hp : p < N) (hq : q < N) (h : Adj p q) : ∃ f : D.Q p ⟶ D.Q q, Gen κ f :=
  exists_gen_shift _ _ (sh_eq hp hq h) (D.exists_gen (by rw [pos_vq hp, pos_vq hq]; exact h))

omit [∀ n : ℤ, (shiftFunctor C n).Linear κ] in
lemma zeroQ {p q : ℕ} (hp : p < N) (hq : q < N) {n : ℤ} (h : ¬ (n = 0 ∧ Adj p q)) (f : D.Q p ⟶ (D.Q q)⟦n⟧) :
    f = 0 := by
  let e := (shiftFunctorAdd' C (sh q) n (sh q + n) rfl).app (D.T (vq N q))
  obtain ⟨f₀, hf⟩ := exists_unshift (D.T (vq N p)) (D.T (vq N q)) (a := sh p) (b := sh q + n)
    (n := sh q + n - sh p) (by omega) (f ≫ e.inv)
  have h0 : f₀ = 0 := by
    by_cases ha : Adj p q
    · refine D.hom_zero_deg (by rw [pos_vq hp, pos_vq hq]; exact ha) ?_ f₀
      have h1 := sh_eq hp hq ha
      have h2 : n ≠ 0 := fun h' => h ⟨h', ha⟩
      omega
    · exact D.hom_zero (by rw [pos_vq hp, pos_vq hq]; exact ha) f₀
  rw [h0, Functor.map_zero, zero_comp] at hf
  exact (cancel_mono e.inv).mp (hf.trans zero_comp.symm)

open Classical in
/-- The generator of `Hom(Q q, Q (q+1))`. -/
noncomputable def α (q : ℕ) : D.Q q ⟶ D.Q (q + 1) :=
  if h : q + 1 < N then (D.exists_genQ (by omega) h (Or.inr (Or.inl rfl))).choose else 0

lemma gen_α {q : ℕ} (h : q + 1 < N) : Gen κ (D.α q) := by
  unfold α
  rw [dite_eq_left h]
  exact (D.exists_genQ (by omega) h (Or.inr (Or.inl rfl))).choose_spec

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ n : ℤ, (shiftFunctor C n).Linear κ] in
/-- A non-zero element of a line generates it. -/
lemma gen_of_ne {X Y : C} {f g : X ⟶ Y} (hf : Gen κ f) (hg : g ≠ 0) : Gen κ g := by
  obtain ⟨c, rfl⟩ := hf.2 g
  have hc : c ≠ 0 := by rintro rfl; exact hg (zero_smul _ _)
  refine ⟨hg, fun h => ?_⟩
  obtain ⟨d, rfl⟩ := hf.2 h
  exact ⟨d * c⁻¹, by rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]⟩

lemma comp_α_ne {p : ℕ} (he : Even p) (h : p + 2 < N) : D.α p ≫ D.α (p + 1) ≠ 0 := by
  intro h0
  have e1 := sh_eq (N := N) (p := p) (q := p + 1) (by omega) (by omega) (Or.inr (Or.inl rfl))
  have e2 := sh_eq (N := N) (p := p + 1) (q := p + 1 + 1) (by omega) (by omega) (Or.inr (Or.inl rfl))
  obtain ⟨f, hf⟩ := exists_unshift (D.T (vq N p)) (D.T (vq N (p + 1))) e1 (D.α p)
  obtain ⟨g, hg⟩ := exists_unshift (D.T (vq N (p + 1))) (D.T (vq N (p + 1 + 1))) e2 (D.α (p + 1))
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact (D.gen_α (q := p) (by omega)).1 (hf.trans (by rw [Functor.map_zero]; exact zero_comp))
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact (D.gen_α (q := p + 1) (by omega)).1 (hg.trans (by rw [Functor.map_zero]; exact zero_comp))
  rw [hf, hg] at h0
  have hp0 : pos (vq N p) = p := pos_vq (by omega)
  have hp1 : pos (vq N (p + 1)) = p + 1 := pos_vq (by omega)
  have hp2 : pos (vq N (p + 1 + 1)) = p + 2 := pos_vq (by omega)
  have hb : ∀ {i j : Fin N}, Adj (pos i) (pos j) → ∀ v, ¬ Between i j v := fun ha v hv =>
    (hopP_iff κ hθ _ _).mpr ha (hopN_acyclic κ hθ hv)
  have hfus := fun x y : κ => fuse_generator (i := vq N p) (m := vq N (p + 1)) (j := vq N (p + 1 + 1)) κ hθ
    (by rw [hp0]; exact he) (by omega) (by omega) x y
  refine D.comp _ _ _ (hb ?_) (hb ?_) (hb ?_) (hfus 1 1).1 ?_ _ _ f g hf0 hg0 (comp_unshift _ _ _ e1 e2 f g h0)
  · rw [hp0, hp1]; exact Or.inr (Or.inl rfl)
  · rw [hp1, hp2]; exact Or.inr (Or.inl rfl)
  · rw [hp0, hp2]; exact Or.inr (Or.inr ⟨he, rfl⟩)
  · intro x y hx hy
    exact fun h' => mul_ne_zero hx hy ((hfus x y).2.symm.trans h')

/-- **The thimbles of `T^N` form a `ThimbleCollection`.** -/
noncomputable def coll : ThimbleCollection κ C N where
  Q := D.Q
  α := D.α
  zero p hp q hq n h f := D.zeroQ hp hq h f
  gen_id p hp := by
    obtain ⟨f, hf⟩ := D.exists_genQ hp hp (Or.inl rfl)
    refine gen_of_ne hf fun h => hf.1 ?_
    rw [← Category.comp_id f, h, comp_zero]
  gen_α p hp := D.gen_α hp
  gen_αα p he hp := by
    obtain ⟨f, hf⟩ := D.exists_genQ (p := p) (q := p + 1 + 1) (by omega) hp (Or.inr (Or.inr ⟨he, rfl⟩))
    exact gen_of_ne hf (D.comp_α_ne he hp)

omit [NeZero N] [∀ n : ℤ, (shiftFunctor C n).Linear κ] in
lemma vq_pos [NeZero N] (i : Fin N) : vq N (pos i) = i := pos_injective (pos_vq (pos_lt i))

lemma coll_generates : Generates D.coll.Q N := by
  intro P h1 h2 h3 h4 h5
  refine D.generates P h1 h2 h3 h4 fun i => ?_
  have h6 := h2 _ (-sh (pos i)) (h5 (pos i) (pos_lt i))
  refine h1 _ _ ⟨?_⟩ h6
  exact shiftShiftNeg (D.T (vq N (pos i))) (sh (pos i)) ≪≫ eqToIso (by rw [vq_pos])

/-- `Φ^(N+1) = [2]` on the thimbles, if `Φ T_1 = T_0`. -/
theorem rotation_pow (hN : 1 < N) {F : C ⥤ C} (hF : ExactAut κ F)
    (h1 : Nonempty (F.obj (D.T ⟨1, hN⟩) ≅ D.T ⟨0, by omega⟩)) (i : Fin N) :
    IsShiftTwo (fpow F (N + 1)) (D.T i) := by
  have hv0 : vq N 0 = ⟨0, by omega⟩ := by
    refine pos_injective ((pos_vq (by omega)).trans ?_)
    unfold pos; simp only; split_ifs <;> omega
  have hv1 : vq N (if N = 2 then 1 else 2) = ⟨1, hN⟩ := by
    refine pos_injective ((pos_vq (by split_ifs <;> omega)).trans ?_)
    unfold pos; simp only; split_ifs <;> omega
  have hs1 : sh (if N = 2 then 1 else 2) = 1 := by unfold sh; split_ifs <;> rfl
  have e0 : D.Q 0 ≅ D.T ⟨0, by omega⟩ := (shiftFunctorZero C ℤ).app _ ≪≫ eqToIso (congrArg D.T hv0)
  have e1 : (D.Q (if N = 2 then 1 else 2))⟦(-1 : ℤ)⟧ ≅ D.T ⟨1, hN⟩ :=
    eqToIso (by unfold Q; rw [hs1, hv1]) ≪≫ shiftShiftNeg (D.T ⟨1, hN⟩) (1 : ℤ)
  obtain ⟨e⟩ := h1
  have key := D.coll.rotation_pow_thimble D.coll_generates hF hN ⟨F.mapIso e1 ≪≫ e ≪≫ e0.symm⟩ (pos i) (pos_lt i)
  have h2 : IsShiftTwo (fpow F (N + 1)) (D.T (vq N (pos i))) := isShiftTwo_of_shift (hF.pow _) (m := sh (pos i)) key
  rwa [vq_pos] at h2

end ThimbleData

end Thimbles.Rot
