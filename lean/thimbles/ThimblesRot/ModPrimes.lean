-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import Mathlib

/-!
# A complex of free abelian groups is determined by its reductions modulo all primes (Step 1 of the paper)

`C` is a complex of free abelian groups of finite rank, bounded above, and `red p C = 𝔽_p ⊗ C`.

* `homotopyEquiv_zero`: if `red p C` is acyclic for all primes `p`, then `C` is contractible.
* `homotopyEquiv_int`: if `red p C` has the cohomology `𝔽_p` in degree `0` for all primes `p`, then `C` is homotopy equivalent
  to `ℤ` in degree `0`.

The first part is elementary algebra of abelian groups; the second part translates it into complexes.
-/

namespace Thimbles.Rot.ModPrimes

/-! ### Abelian groups -/

/-- A finitely generated abelian group which is divisible by every prime is `0`. -/
lemma eq_zero_of_divisible {M : Type} [AddCommGroup M] [Module.Finite ℤ M]
    (h : ∀ p : ℕ, p.Prime → ∀ m : M, ∃ m', m = (p : ℤ) • m') (m : M) : m = 0 := by
  obtain ⟨r, hr1, hr2⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (Ideal.span {(2 : ℤ)})
    (⊤ : Submodule ℤ M) Module.Finite.fg_top (fun m _ => by
      obtain ⟨m', hm⟩ := h 2 Nat.prime_two m
      rw [hm]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial)
  have hr0 : r.natAbs ≠ 0 := by
    intro h0
    rw [Int.natAbs_eq_zero.mp h0, Ideal.mem_span_singleton] at hr1
    omega
  have key : ∀ k : ℕ, k ≠ 0 → (∀ m : M, (k : ℤ) • m = 0) → ∀ m : M, m = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk hkm m
      by_cases h1 : k = 1
      · subst h1; simpa using hkm m
      · obtain ⟨l, hl⟩ := Nat.minFac_dvd k
        have hp := Nat.minFac_prime h1
        have hl0 : l ≠ 0 := by rintro rfl; exact hk hl
        refine ih l ?_ hl0 (fun m => ?_) m
        · conv_rhs => rw [hl]
          exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hl0) hp.one_lt
        · obtain ⟨m', rfl⟩ := h _ hp m
          rw [smul_smul, ← Nat.cast_mul, mul_comm, ← hl]
          exact hkm m'
  refine key _ hr0 (fun m => ?_) m
  have h1 := hr2 m trivial
  rcases Int.natAbs_eq r with h2 | h2
  · rw [← h2]; exact h1
  · rw [show (r.natAbs : ℤ) = -r by omega, neg_smul, h1, neg_zero]

section plain

variable {A B C D E : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]

/-- `A → B → C` is exact at `B` modulo `p`. -/
def ExactMod (p : ℕ) (f : A →+ B) (g : B →+ C) : Prop :=
  ∀ x y, g x = (p : ℤ) • y → ∃ u v, x = f u + (p : ℤ) • v

variable (f : A →+ B) (g : B →+ C)

/-- The cohomology of `A → B → C`. -/
abbrev Coh : Type := g.ker ⧸ (f.range.comap g.ker.subtype)

/-- The class of a cocycle. -/
abbrev cls : g.ker →+ Coh f g := QuotientAddGroup.mk' _

lemma cls_surjective : Function.Surjective (cls f g) := QuotientAddGroup.mk'_surjective _

lemma cls_eq_zero (z : g.ker) : cls f g z = 0 ↔ ∃ u, f u = z := QuotientAddGroup.eq_zero_iff z

instance [Module.Finite ℤ B] : Module.Finite ℤ (Coh f g) := by
  have h1 : Module.Finite ℤ g.toIntLinearMap.ker := inferInstance
  have h2 : Module.Finite ℤ g.ker := h1
  exact Module.Finite.of_surjective (cls f g).toIntLinearMap (cls_surjective f g)

variable [Module.IsTorsionFree ℤ C] {f g}

lemma cocycle_of_lift (hgf : ∀ a, g (f a) = 0) {p : ℕ} (hp : p ≠ 0) {x v : B} {u : A} (hx : g x = 0)
    (h : x = f u + (p : ℤ) • v) : g v = 0 := by
  rw [h, map_add, hgf, zero_add, map_zsmul] at hx
  exact (smul_eq_zero.mp hx).resolve_left (by exact_mod_cast hp)

/-- Exactness modulo `p` makes the cohomology divisible by `p`. -/
lemma divisible (hgf : ∀ a, g (f a) = 0) {p : ℕ} (hp : p ≠ 0) (z : g.ker) (hz : ∃ u v, (z : B) = f u + (p : ℤ) • v) : ∃ m, cls f g z = (p : ℤ) • m := by
  obtain ⟨u, v, hv⟩ := hz
  refine ⟨cls f g ⟨v, cocycle_of_lift hgf hp z.2 hv⟩, ?_⟩
  rw [← map_zsmul, ← sub_eq_zero, ← map_sub, cls_eq_zero]
  refine ⟨u, ?_⟩
  change _ = (z : B) - (p : ℤ) • v
  rw [hv, add_sub_cancel_right]

theorem exact_of_mod [Module.Finite ℤ B] (hgf : ∀ a, g (f a) = 0) (h : ∀ p : ℕ, p.Prime → ExactMod p f g) (x : B)
    (hx : g x = 0) : ∃ u, f u = x := by
  have h1 : ∀ m : Coh f g, m = 0 := by
    refine eq_zero_of_divisible fun p hp m => ?_
    obtain ⟨z, rfl⟩ := cls_surjective f g m
    have h2 : ∀ x, g x = 0 → ∃ u v, x = f u + (p : ℤ) • v := fun x hx => h p hp x 0 (by rw [hx, smul_zero])
    exact divisible hgf hp.ne_zero z (h2 _ z.2)
  exact (cls_eq_zero f g ⟨x, hx⟩).mp (h1 _)

/-- `A₀ → A → B → C → D` is exact at `A` and `C` modulo all primes, and modulo `2` the cohomology at `B` has one
non-zero element.  Then the cohomology at `B` is `ℤ`. -/
theorem exists_generator [Module.Finite ℤ B] [Module.Finite ℤ C] [Module.IsTorsionFree ℤ B] [Module.IsTorsionFree ℤ D]
    {e : E →+ A} {k : C →+ D} (hfe : ∀ a, f (e a) = 0) (hgf : ∀ a, g (f a) = 0) (hkg : ∀ a, k (g a) = 0)
    (hA : ∀ p : ℕ, p.Prime → ExactMod p e f) (hC : ∀ p : ℕ, p.Prime → ExactMod p g k)
    (h1 : ∀ x y, g x = 0 → g y = 0 → (∃ u v, x = f u + (2 : ℤ) • v) ∨ (∃ u v, y = f u + (2 : ℤ) • v) ∨
      (∃ u v, x + y = f u + (2 : ℤ) • v))
    (h0 : ¬ ExactMod 2 f g) :
    ∃ x₀, g x₀ = 0 ∧ (∀ x, g x = 0 → ∃ (a : ℤ) (w : A), x = a • x₀ + f w) ∧
      ∀ (a : ℤ) (w : A), a • x₀ = f w → a = 0 := by
  -- no torsion
  have htors : ∀ p : ℕ, p.Prime → ∀ m : Coh f g, (p : ℤ) • m = 0 → m = 0 := by
    intro p hp m hm
    obtain ⟨z, rfl⟩ := cls_surjective f g m
    rw [← map_zsmul, cls_eq_zero] at hm
    obtain ⟨u, hu⟩ := hm
    have hu' : f u = (p : ℤ) • (z : B) := hu
    obtain ⟨u', v, hv⟩ := hA p hp u z hu'
    rw [cls_eq_zero]
    refine ⟨v, ?_⟩
    have h1 : (p : ℤ) • (f v - z) = 0 := by
      rw [smul_sub, ← hu', hv, map_add, hfe, zero_add, map_zsmul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left (by exact_mod_cast hp.ne_zero))
  have htors' : ∀ k : ℕ, k ≠ 0 → ∀ m : Coh f g, (k : ℤ) • m = 0 → m = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk m hm
      by_cases h1 : k = 1
      · subst h1; simpa using hm
      · obtain ⟨l, hl⟩ := Nat.minFac_dvd k
        have hp := Nat.minFac_prime h1
        have hl0 : l ≠ 0 := by rintro rfl; exact hk hl
        refine ih l ?_ hl0 m (htors _ hp _ ?_)
        · conv_rhs => rw [hl]
          exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hl0) hp.one_lt
        · rw [smul_smul, ← Nat.cast_mul, ← hl]; exact hm
  have hTF : Module.IsTorsionFree ℤ (Coh f g) := by
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun k m hkm => ?_
    by_cases hk : k = 0
    · exact Or.inl hk
    · refine Or.inr (htors' k.natAbs (by omega) m ?_)
      rcases Int.natAbs_eq k with h2 | h2
      · rw [← h2]; exact hkm
      · rw [show (k.natAbs : ℤ) = -k by omega, neg_smul, hkm, neg_zero]
  let b := Module.Free.chooseBasis ℤ (Coh f g)
  have hdiv : ∀ (z : g.ker), (∃ u v, (z : B) = f u + (2 : ℤ) • v) → ∀ i, (2 : ℤ) ∣ b.repr (cls f g z) i := by
    rintro z ⟨u, v, hv⟩ i
    refine ⟨b.repr (cls f g ⟨v, cocycle_of_lift hgf two_ne_zero z.2 hv⟩) i, ?_⟩
    have h2 : cls f g z = (2 : ℤ) • cls f g ⟨v, cocycle_of_lift hgf two_ne_zero z.2 hv⟩ := by
      rw [← map_zsmul, ← sub_eq_zero, ← map_sub, cls_eq_zero]
      refine ⟨u, ?_⟩
      change _ = (z : B) - (2 : ℤ) • v
      rw [hv, add_sub_cancel_right]
    rw [h2, map_smul, smul_apply, smul_eq_mul]
  -- at most one generator
  have hsub : Subsingleton (Module.Free.ChooseBasisIndex ℤ (Coh f g)) := by
    refine ⟨fun i j => ?_⟩
    by_contra hij
    obtain ⟨x, hx⟩ := cls_surjective f g (b i)
    obtain ⟨y, hy⟩ := cls_surjective f g (b j)
    rcases h1 x y x.2 y.2 with h2 | h2 | h2
    · have h3 := hdiv x h2 i
      rw [hx] at h3; simp at h3
    · have h3 := hdiv y h2 j
      rw [hy] at h3; simp at h3
    · have h3 := hdiv (x + y) h2 i
      rw [map_add, hx, hy, map_add, add_apply] at h3
      simp [Ne.symm hij] at h3
  -- at least one generator
  have hne : Nonempty (Module.Free.ChooseBasisIndex ℤ (Coh f g)) := by
    by_contra he
    rw [not_nonempty_iff] at he
    have hz : ∀ m : Coh f g, m = 0 := fun m => b.ext_elem fun i => isEmptyElim i
    refine h0 fun x y hxy => ?_
    have hy0 : k y = 0 := by
      have h2 : ((2 : ℕ) : ℤ) • k y = 0 := by rw [← map_zsmul, ← hxy, hkg]
      exact (smul_eq_zero.mp h2).resolve_left (by decide)
    obtain ⟨w, hw⟩ := exact_of_mod hkg hC y hy0
    have h2 : g (x - ((2 : ℕ) : ℤ) • w) = 0 := by rw [map_sub, map_zsmul, hw, hxy, sub_self]
    obtain ⟨u, hu⟩ := (cls_eq_zero f g ⟨_, h2⟩).mp (hz _)
    exact ⟨u, w, by rw [hu]; exact (sub_add_cancel _ _).symm⟩
  obtain ⟨i⟩ := hne
  obtain ⟨⟨x₀, hx₀⟩, hb⟩ := cls_surjective f g (b i)
  refine ⟨x₀, hx₀, fun x hx => ?_, fun a w ha => ?_⟩
  · have h1 : cls f g ⟨x, hx⟩ = (b.repr (cls f g ⟨x, hx⟩) i) • b i := by
      conv_lhs => rw [← b.sum_repr (cls f g ⟨x, hx⟩)]
      exact Fintype.sum_eq_single i fun j hj => absurd (Subsingleton.elim j i) hj
    rw [← hb, ← map_zsmul, ← sub_eq_zero, ← map_sub, cls_eq_zero] at h1
    obtain ⟨w, hw⟩ := h1
    refine ⟨b.repr (cls f g ⟨x, hx⟩) i, w, ?_⟩
    rw [hw]
    exact (add_sub_cancel _ _).symm
  · have h1 : a • b i = 0 := by
      rw [← hb, ← map_zsmul, cls_eq_zero]; exact ⟨w, ha.symm⟩
    have h2 := congrArg (fun m => b.repr m i) h1
    simpa using h2

end plain

/-! ### Complexes -/

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

/-- `𝔽_p ⊗ C`. -/
noncomputable def red (p : ℕ) (C : CochainComplex (ModuleCat.{0} ℤ) ℤ) : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  ((tensorLeft (ModuleCat.of ℤ (ZMod p))).mapHomologicalComplex (ComplexShape.up ℤ)).obj C

section elements

variable (K : CochainComplex (ModuleCat.{0} ℤ) ℤ)

/-- The differential as an additive function. -/
def dd (n m : ℤ) : K.X n →+ K.X m := (K.d n m).hom.toAddMonoidHom

lemma dd_dd (a b c : ℤ) (x : K.X a) : dd K b c (dd K a b x) = 0 :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.d_comp_d a b c)) x

lemma isZero_homology_iff (n : ℤ) : IsZero (K.homology n) ↔
    ∀ x, dd K n (n + 1) x = 0 → ∃ y, dd K (n - 1) n y = x := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology, K.exactAt_iff' (n - 1) n (n + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  rfl

lemma π_eq_zero {R : Type} [CommRing R] (S : ShortComplex (ModuleCat.{0} R)) (z : LinearMap.ker S.g.hom) :
    S.moduleCatLeftHomologyData.π.hom z = 0 ↔ ∃ y, S.f.hom y = z := by
  refine (Submodule.Quotient.mk_eq_zero _).trans ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩

/-- The class of a cocycle, with values in a group isomorphic to the cohomology. -/
lemma exists_class {A : ModuleCat.{0} ℤ} (n : ℤ) (e : Nonempty (K.homology n ≅ A)) :
    ∃ φ : (dd K n (n + 1)).ker →+ A, ∀ z, φ z = 0 ↔ ∃ y, dd K (n - 1) n y = z := by
  obtain ⟨e⟩ := e
  let S := K.sc' (n - 1) n (n + 1)
  let e1 : S.homology ≅ K.homology n := ShortComplex.homologyMapIso (K.isoSc' (n - 1) n (n + 1) (by simp) (by simp)).symm
  let e2 : S.moduleCatLeftHomologyData.H ⟶ A := (S.moduleCatHomologyIso.symm ≪≫ e1 ≪≫ e).hom
  let π := S.moduleCatLeftHomologyData.π
  refine ⟨AddMonoidHom.mk' (fun z => e2.hom (π.hom ⟨z.1, z.2⟩)) (fun a b => ?_), fun z => ?_⟩
  · rw [← map_add, ← map_add]; rfl
  have h1 : Function.Injective e2.hom := (ModuleCat.mono_iff_injective e2).mp inferInstance
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (π_eq_zero S ⟨z.1, z.2⟩).mp (h1 (h.trans (map_zero e2.hom).symm))
  · exact (congrArg e2.hom ((π_eq_zero S ⟨z.1, z.2⟩).mpr h)).trans (map_zero e2.hom)

end elements

section reduction

variable (p : ℕ) (C : CochainComplex (ModuleCat.{0} ℤ) ℤ)

/-- `x ↦ 1 ⊗ x`. -/
noncomputable def ι (n : ℤ) : C.X n →+ (red p C).X n :=
  (TensorProduct.mk ℤ (ZMod p) (C.X n) 1).toAddMonoidHom

lemma dd_ι (n m : ℤ) (x : C.X n) : dd (red p C) n m (ι p C n x) = ι p C m (dd C n m x) := rfl

/-- `a ↦ a ⊗ x`. -/
noncomputable def ι' (n : ℤ) (x : C.X n) : ZMod p →+ (red p C).X n :=
  ((TensorProduct.mk ℤ (ZMod p) (C.X n)).flip x).toAddMonoidHom

lemma ι_smul (n : ℤ) (x : C.X n) : ι p C n ((p : ℤ) • x) = 0 := by
  rw [map_zsmul]
  change (p : ℤ) • ι' p C n x 1 = 0
  rw [← map_zsmul]
  have : (p : ℤ) • (1 : ZMod p) = 0 := by simp
  rw [this, map_zero]

lemma ι_surjective (n : ℤ) : Function.Surjective (ι p C n) := by
  intro t
  change ZMod p ⊗[ℤ] (C.X n) at t
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
    refine ⟨a • x, ?_⟩
    rw [map_zsmul]
    change a • ι' p C n x 1 = ι' p C n x a
    rw [← map_zsmul]; congr 1; simp
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ _ _⟩

lemma ι_eq_zero {n : ℤ} [Module.Free ℤ (C.X n)] [Module.Finite ℤ (C.X n)] {x : C.X n} (h : ι p C n x = 0) :
    ∃ v, x = (p : ℤ) • v := by
  let b := (Module.Free.chooseBasis ℤ (C.X n)).equivFun
  let e : C.X n ≃+ (Module.Free.ChooseBasisIndex ℤ (C.X n) → ℤ) := b.toAddEquiv
  have h1 : ∀ i, (p : ℤ) ∣ e x i := by
    intro i
    let f : ZMod p ⊗[ℤ] (C.X n) →ₗ[ℤ] ZMod p := TensorProduct.lift
      ((LinearMap.mul ℤ (ZMod p)).compl₂ ((Int.castAddHom (ZMod p)).toIntLinearMap ∘ₗ LinearMap.proj i ∘ₗ b.toLinearMap))
    have h2 : f ((1 : ZMod p) ⊗ₜ[ℤ] x) = 0 := by
      have : (1 : ZMod p) ⊗ₜ[ℤ] x = 0 := h
      rw [this, map_zero]
    have h3 : (1 : ZMod p) * (e x i : ZMod p) = 0 := h2
    rw [one_mul] at h3
    exact (CharP.intCast_eq_zero_iff (ZMod p) p _).mp h3
  choose c hc using h1
  refine ⟨e.symm c, e.injective ?_⟩
  rw [map_zsmul, e.apply_symm_apply]
  exact funext fun i => hc i

/-- `Cⁿ⁻¹ → Cⁿ → Cⁿ⁺¹` is exact modulo `p` if the cohomology of `𝔽_p ⊗ C` is zero in degree `n`. -/
lemma exactMod_iff [∀ n, Module.Free ℤ (C.X n)] [∀ n, Module.Finite ℤ (C.X n)] (n : ℤ) :
    IsZero ((red p C).homology n) ↔ ExactMod p (dd C (n - 1) n) (dd C n (n + 1)) := by
  rw [isZero_homology_iff]
  constructor
  · intro h x y hxy
    obtain ⟨t, ht⟩ := h (ι p C n x) (by rw [dd_ι, hxy, ι_smul])
    obtain ⟨u, rfl⟩ := ι_surjective p C _ t
    rw [dd_ι, ← sub_eq_zero, ← map_sub] at ht
    obtain ⟨v, hv⟩ := ι_eq_zero p C ht
    exact ⟨u, -v, by rw [zsmul_neg, ← hv]; abel⟩
  · intro h t ht
    obtain ⟨x, rfl⟩ := ι_surjective p C _ t
    rw [dd_ι] at ht
    obtain ⟨y, hy⟩ := ι_eq_zero p C ht
    obtain ⟨u, v, rfl⟩ := h x y hy
    exact ⟨ι p C _ u, by rw [dd_ι, map_add, ι_smul, add_zero]⟩

end reduction

lemma canon_free (M : ModuleCat.{0} ℤ) [h : Module.Free ℤ M] :
    @Module.Free ℤ M _ _ (AddCommGroup.toIntModule M) := by
  convert h; exact Subsingleton.elim _ _

lemma canon_finite (M : ModuleCat.{0} ℤ) [h : Module.Finite ℤ M] :
    @Module.Finite ℤ M _ _ (AddCommGroup.toIntModule M) := by
  convert h; exact Subsingleton.elim _ _

section universal
variable (C : CochainComplex (ModuleCat.{0} ℤ) ℤ) [∀ n, Module.Free ℤ (C.X n)] [∀ n, Module.Finite ℤ (C.X n)]

/-- If the cohomology in degree `n` vanishes modulo all primes, it vanishes. -/
theorem isZero_of_mod {n : ℤ} (h : ∀ p : ℕ, p.Prime → IsZero ((red p C).homology n)) : IsZero (C.homology n) := by
  rw [isZero_homology_iff]
  have := canon_free (C.X (n + 1))
  have := canon_finite (C.X n)
  exact exact_of_mod (fun a => dd_dd C _ _ _ a) fun p hp => (exactMod_iff p C n).mp (h p hp)

/-- If the cohomology modulo `p` is `𝔽_p` in degree `0` and `0` elsewhere, for all primes `p`, there is a cocycle `x₀` such
that every cocycle of degree `0` is cohomologous to exactly one multiple of `x₀`. -/
theorem exists_generator' (h : ∀ p : ℕ, p.Prime → ∀ n : ℤ, n ≠ 0 → IsZero ((red p C).homology n))
    (h0 : ∀ p : ℕ, p.Prime → Nonempty ((red p C).homology 0 ≅ ModuleCat.of ℤ (ZMod p))) :
    ∃ x₀ : C.X 0, dd C 0 1 x₀ = 0 ∧ (∀ x, dd C 0 1 x = 0 → ∃ (a : ℤ) (w : _), x = a • x₀ + dd C (-1) 0 w) ∧
      ∀ (a : ℤ) (w : _), a • x₀ = dd C (-1) 0 w → a = 0 := by
  have hF := fun n => canon_free (C.X n)
  have hG := fun n => canon_finite (C.X n)
  refine exists_generator (e := dd C (-2) (-1)) (k := dd C 1 2) (fun a => dd_dd C _ _ _ a) (fun a => dd_dd C _ _ _ a)
    (fun a => dd_dd C _ _ _ a) (fun p hp => (exactMod_iff p C (-1)).mp (h p hp _ (by decide)))
    (fun p hp => (exactMod_iff p C 1).mp (h p hp _ (by decide))) ?_ ?_
  · intro x y hx hy
    obtain ⟨φ, hφ⟩ := exists_class (red 2 C) 0 (h0 2 Nat.prime_two)
    have hker : ∀ z, dd C 0 1 z = 0 → dd (red 2 C) 0 (0 + 1) (ι 2 C 0 z) = 0 := by
      intro z hz
      rw [dd_ι]
      exact (congrArg (ι 2 C 1) hz).trans (map_zero _)
    have key : ∀ z (hz : dd C 0 1 z = 0), φ ⟨ι 2 C 0 z, hker z hz⟩ = 0 →
        ∃ u v, z = dd C (-1) 0 u + (2 : ℤ) • v := by
      intro z hz h1
      obtain ⟨t, ht⟩ := (hφ _).mp h1
      obtain ⟨u, rfl⟩ := ι_surjective 2 C _ t
      have ht' : ι 2 C 0 (dd C (-1) 0 u) = ι 2 C 0 z := ht
      rw [← sub_eq_zero, ← map_sub] at ht'
      obtain ⟨v, hv⟩ := ι_eq_zero 2 C ht'
      have hv' : dd C (-1) 0 u - z = (2 : ℤ) • v := hv
      exact ⟨u, -v, by rw [zsmul_neg, ← hv']; abel⟩
    have hF2 : ∀ a c : ZMod 2, a = 0 ∨ c = 0 ∨ a + c = 0 := by decide
    rcases hF2 (φ ⟨ι 2 C 0 x, hker x hx⟩) (φ ⟨ι 2 C 0 y, hker y hy⟩) with h2 | h2 | h2
    · exact Or.inl (key x hx h2)
    · exact Or.inr (Or.inl (key y hy h2))
    · refine Or.inr (Or.inr (key (x + y) (by rw [map_add, hx, hy, add_zero]) (Eq.trans ?_ h2)))
      refine Eq.trans (congrArg φ ?_) (map_add φ _ _)
      exact Subtype.ext (map_add (ι 2 C 0) x y)
  · intro h1
    obtain ⟨e⟩ := h0 2 Nat.prime_two
    have h3 := ModuleCat.subsingleton_of_isZero (((exactMod_iff 2 C 0).mpr h1).of_iso e.symm)
    exact absurd (@Subsingleton.elim (ZMod 2) h3 1 0) (by decide)

end universal

end Thimbles.Rot.ModPrimes
