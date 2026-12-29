-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProj.Euler

/-!
# Linear maps between forms, and two commuting Koszul differentials

A linear map `Y : Frm → Frm` has type `(p, q, m)` if it maps `⋀^p` to `⋀^q` with coefficients that
are homogeneous polynomials of degree `m`, and is zero on `⋀^p'`, `p' ≠ p`.
The two differentials are `Y ↦ Y ∘ euler` and `Y ↦ euler ∘ Y`.

* `exact_right`, `exact_right_zero`: exactness for `Y ↦ Y ∘ euler`;
* `exact_left`, `exact_left_zero`: exactness for `Y ↦ euler ∘ Y`;
* `exact_both`: if `euler ∘ Y ∘ euler = 0` and the degree is positive, then
  `Y = euler ∘ Y₁ + Y₂ ∘ euler`.
-/

universe u

open MvPolynomial
open scoped TensorProduct

namespace ThimblesProj

variable {R : Type u} [CommRing R] {N : ℕ}

/-- Linear maps between forms with polynomial coefficients. -/
abbrev FEnd (R : Type u) [CommRing R] (N : ℕ) := Frm R N →ₗ[Pol R N] Frm R N

/-- The entry `(I, J)` of a linear map in the standard bases. -/
noncomputable def ent (Y : FEnd R N) (I J : Finset (Fin N)) : Pol R N :=
  (fb R N).repr (Y (fb R N I)) J

/-- The linear map with given entries. -/
noncomputable def ofEnt (M : Finset (Fin N) → Finset (Fin N) → Pol R N) : FEnd R N :=
  (fb R N).constr (Pol R N) fun I => ∑ J, M I J • fb R N J

lemma ent_ofEnt (M : Finset (Fin N) → Finset (Fin N) → Pol R N) (I J : Finset (Fin N)) :
    ent (ofEnt M) I J = M I J := by
  rw [ent, ofEnt, Module.Basis.constr_basis, Module.Basis.repr_sum_self]

lemma ext_ent {Y Y' : FEnd R N} (h : ∀ I J, ent Y I J = ent Y' I J) : Y = Y' :=
  (fb R N).ext fun I => (fb R N).repr.injective (Finsupp.ext fun J => h I J)

lemma ent_add (Y Y' : FEnd R N) (I J : Finset (Fin N)) :
    ent (Y + Y') I J = ent Y I J + ent Y' I J := by
  simp [ent]

lemma ent_sub (Y Y' : FEnd R N) (I J : Finset (Fin N)) :
    ent (Y - Y') I J = ent Y I J - ent Y' I J := by
  simp [ent]

lemma ent_zero (I J : Finset (Fin N)) : ent (0 : FEnd R N) I J = 0 := by
  simp [ent]

lemma ent_euler_comp (Y : FEnd R N) (I J : Finset (Fin N)) :
    ent (euler R N ∘ₗ Y) I J = kos (ent Y I) J := by
  rw [ent, LinearMap.comp_apply, repr_euler]
  rfl

lemma ent_comp_euler (Y : FEnd R N) (I J : Finset (Fin N)) :
    ent (Y ∘ₗ euler R N) I J = dkos (fun K => ent Y K J) I := by
  rw [ent, LinearMap.comp_apply, euler_fb, map_sum, map_sum, sum_apply, dkos]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_mul_assoc]
  rfl

/-- `Y` maps `⋀^p` to `⋀^q` with homogeneous coefficients of degree `m`, and the other `⋀^p'`
to `0`. -/
structure Typ (p q : ℤ) (m : ℕ) (Y : FEnd R N) : Prop where
  hom : ∀ I J, (ent Y I J).IsHomogeneous m
  src : ∀ I J, (I.card : ℤ) ≠ p → ent Y I J = 0
  tgt : ∀ I J, (J.card : ℤ) ≠ q → ent Y I J = 0

lemma Typ.zero (p q : ℤ) (m : ℕ) : Typ p q m (0 : FEnd R N) :=
  ⟨fun _ _ => by rw [ent_zero]; exact isHomogeneous_zero _ _ _, fun _ _ _ => ent_zero _ _,
    fun _ _ _ => ent_zero _ _⟩

lemma Typ.add {p q : ℤ} {m : ℕ} {Y Y' : FEnd R N} (h : Typ p q m Y) (h' : Typ p q m Y') :
    Typ p q m (Y + Y') :=
  ⟨fun I J => by rw [ent_add]; exact (h.hom I J).add (h'.hom I J),
    fun I J hI => by rw [ent_add, h.src I J hI, h'.src I J hI, add_zero],
    fun I J hJ => by rw [ent_add, h.tgt I J hJ, h'.tgt I J hJ, add_zero]⟩

lemma Typ.sub {p q : ℤ} {m : ℕ} {Y Y' : FEnd R N} (h : Typ p q m Y) (h' : Typ p q m Y') :
    Typ p q m (Y - Y') :=
  ⟨fun I J => by rw [ent_sub]; exact (h.hom I J).sub (h'.hom I J),
    fun I J hI => by rw [ent_sub, h.src I J hI, h'.src I J hI, sub_zero],
    fun I J hJ => by rw [ent_sub, h.tgt I J hJ, h'.tgt I J hJ, sub_zero]⟩

private lemma smul_X_mul_isHomogeneous {m : ℕ} (u : ℤˣ) (i : Fin N) {f : Pol R N}
    (hf : f.IsHomogeneous m) : (u • (X i * f)).IsHomogeneous (m + 1) := by
  refine smul_isHomogeneous _ ?_
  rw [add_comm]
  exact (isHomogeneous_X R i).mul hf

lemma Typ.euler_comp {p q : ℤ} {m : ℕ} {Y : FEnd R N} (h : Typ p q m Y) :
    Typ p (q - 1) (m + 1) (euler R N ∘ₗ Y) := by
  refine ⟨fun I J => ?_, fun I J hI => ?_, fun I J hJ => ?_⟩
  · rw [ent_euler_comp]
    exact IsHomogeneous.sum _ _ _ fun i _ => smul_X_mul_isHomogeneous _ _ (h.hom _ _)
  · rw [ent_euler_comp]
    exact Finset.sum_eq_zero fun i _ => by rw [h.src _ _ hI, mul_zero, smul_zero]
  · rw [ent_euler_comp]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [h.tgt, mul_zero, smul_zero]
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]
    push_cast
    omega

lemma Typ.comp_euler {p q : ℤ} {m : ℕ} {Y : FEnd R N} (h : Typ p q m Y) :
    Typ (p + 1) q (m + 1) (Y ∘ₗ euler R N) := by
  refine ⟨fun I J => ?_, fun I J hI => ?_, fun I J hJ => ?_⟩
  · rw [ent_comp_euler]
    exact IsHomogeneous.sum _ _ _ fun i _ => smul_X_mul_isHomogeneous _ _ (h.hom _ _)
  · rw [ent_comp_euler]
    refine Finset.sum_eq_zero fun i hi => ?_
    beta_reduce
    rw [h.src, mul_zero, smul_zero]
    have h1 := Finset.card_erase_add_one hi
    omega
  · rw [ent_comp_euler]
    exact Finset.sum_eq_zero fun i _ => by beta_reduce; rw [h.tgt _ _ hJ, mul_zero, smul_zero]

lemma euler_comp_euler : euler R N ∘ₗ euler R N = 0 := LinearMap.ext euler_euler

/-- **Exactness in the target**, positive degree. -/
theorem exact_left {p q : ℤ} {m : ℕ} {Y : FEnd R N} (h : Typ p q (m + 1) Y)
    (h0 : euler R N ∘ₗ Y = 0) : ∃ Y', Typ p (q + 1) m Y' ∧ Y = euler R N ∘ₗ Y' := by
  have h1 : ∀ I J, kos (ent Y I) J = 0 := fun I J => by rw [← ent_euler_comp, h0, ent_zero]
  choose η h2 h3 h4 using fun I => kos_exact (fun J => h.hom I J) (h1 I)
  refine ⟨ofEnt fun I J => if (I.card : ℤ) = p then η I J else 0, ⟨fun I J => ?_, fun I J hI => ?_,
    fun I J hJ => ?_⟩, ext_ent fun I J => ?_⟩
  · rw [ent_ofEnt]
    split_ifs
    · exact h2 I J
    · exact isHomogeneous_zero _ _ _
  · rw [ent_ofEnt, ite_eq_right hI]
  · rw [ent_ofEnt]
    split_ifs with hI
    · by_cases hq : 0 ≤ q
      · refine h3 I q.toNat (fun K hK => h.tgt _ _ (by omega)) J (by omega)
      · have h5 : ∀ K, ent Y I K = 0 := fun K => h.tgt _ _ (by omega)
        by_cases hJ1 : J.card = 1
        · exact h3 I 1 (fun K _ => h5 K) J (by omega)
        · exact h3 I 0 (fun K _ => h5 K) J (by omega)
    · rfl
  · rw [ent_euler_comp]
    by_cases hI : (I.card : ℤ) = p
    · rw [← h4 I J]
      congr 1
      funext K
      rw [ent_ofEnt, ite_eq_left hI]
    · rw [h.src _ _ hI, eq_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ent_ofEnt, ite_eq_right hI, mul_zero, smul_zero]

/-- **Exactness in the target**, degree `0`. -/
theorem exact_left_zero {p q : ℤ} {Y : FEnd R N} (h : Typ p q 0 Y) (hq : q ≠ 0)
    (h0 : euler R N ∘ₗ Y = 0) : Y = 0 := by
  refine ext_ent fun I J => ?_
  rw [ent_zero]
  exact congrFun (kos_inj (ω := ent Y I) (fun J => h.hom I J)
    (fun J => by rw [← ent_euler_comp, h0, ent_zero]) (h.tgt _ _ (by simpa using hq.symm))) J

/-- **Exactness in the source**, positive degree. -/
theorem exact_right {p q : ℤ} {m : ℕ} {Y : FEnd R N} (h : Typ p q (m + 1) Y)
    (h0 : Y ∘ₗ euler R N = 0) : ∃ Y', Typ (p - 1) q m Y' ∧ Y = Y' ∘ₗ euler R N := by
  have h1 : ∀ J I, dkos (fun K => ent Y K J) I = 0 := fun J I => by
    rw [← ent_comp_euler, h0, ent_zero]
  choose η h2 h3 h4 using fun J => dkos_exact (fun I => h.hom I J) (h1 J)
  refine ⟨ofEnt fun I J => if (J.card : ℤ) = q then η J I else 0, ⟨fun I J => ?_, fun I J hI => ?_,
    fun I J hJ => ?_⟩, ext_ent fun I J => ?_⟩
  · rw [ent_ofEnt]
    split_ifs
    · exact h2 J I
    · exact isHomogeneous_zero _ _ _
  · rw [ent_ofEnt]
    split_ifs with hJ
    · by_cases hp : 0 ≤ p
      · exact h3 J p.toNat (fun K hK => h.src _ _ (by omega)) I (by omega)
      · exact h3 J 0 (fun K _ => h.src _ _ (by omega)) I (by omega)
    · rfl
  · rw [ent_ofEnt, ite_eq_right hJ]
  · rw [ent_comp_euler]
    by_cases hJ : (J.card : ℤ) = q
    · rw [← h4 J I]
      congr 1
      funext K
      rw [ent_ofEnt, ite_eq_left hJ]
    · rw [h.tgt _ _ hJ, eq_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      beta_reduce
      rw [ent_ofEnt, ite_eq_right hJ, mul_zero, smul_zero]

/-- **Exactness in the source**, degree `0`. -/
theorem exact_right_zero {p q : ℤ} {Y : FEnd R N} (h : Typ p q 0 Y) (hp : p ≠ N)
    (h0 : Y ∘ₗ euler R N = 0) : Y = 0 := by
  refine ext_ent fun I J => ?_
  rw [ent_zero]
  exact congrFun (dkos_inj (ω := fun K => ent Y K J) (fun I => h.hom I J)
    (fun I => by rw [← ent_comp_euler, h0, ent_zero])
    (h.src _ _ (by simpa using hp.symm))) I

lemma Typ.eq_zero_of_neg {p q : ℤ} {m : ℕ} {Y : FEnd R N} (h : Typ p q m Y) (hq : q < 0) :
    Y = 0 :=
  ext_ent fun I J => by rw [ent_zero, h.tgt _ _ (by omega)]

/-- **Both differentials together**, positive degree: the kernel of `Y ↦ euler ∘ Y ∘ euler` is
generated by the images of the two differentials. -/
theorem exact_both (q : ℕ) {p : ℤ} {m : ℕ} {Y : FEnd R N} (h : Typ p q (m + 1) Y)
    (h0 : euler R N ∘ₗ Y ∘ₗ euler R N = 0) :
    ∃ Y₁ Y₂, Typ p (q + 1) m Y₁ ∧ Typ (p - 1) q m Y₂ ∧
      Y = euler R N ∘ₗ Y₁ + Y₂ ∘ₗ euler R N := by
  induction q generalizing p m Y with
  | zero =>
    obtain ⟨Y₁, h1, h2⟩ := exact_left h (h.euler_comp.eq_zero_of_neg (by simp))
    exact ⟨Y₁, 0, h1, Typ.zero _ _ _, by rw [LinearMap.zero_comp, add_zero]; exact h2⟩
  | succ q ih =>
    obtain ⟨Y', h1, h2⟩ := exact_right h.euler_comp (by rw [LinearMap.comp_assoc]; exact h0)
    have h3 : Typ (p - 1) q (m + 1) Y' := by
      have : ((q + 1 : ℕ) : ℤ) - 1 = q := by omega
      rwa [this] at h1
    obtain ⟨W₁, W₂, h4, h5, h6⟩ := ih h3 (by
      rw [← h2, ← LinearMap.comp_assoc, euler_comp_euler, LinearMap.zero_comp])
    have h7 : Typ p ((q + 1 : ℕ) : ℤ) (m + 1) (W₁ ∘ₗ euler R N) := by
      have := h4.comp_euler
      rw [sub_add_cancel] at this
      exact_mod_cast this
    obtain ⟨Y₁, h8, h9⟩ := exact_left (h.sub h7) (by
      rw [LinearMap.comp_sub, h2, h6, LinearMap.add_comp, LinearMap.comp_assoc,
        LinearMap.comp_assoc, euler_comp_euler, LinearMap.comp_zero, add_zero]
      exact sub_self (euler R N ∘ₗ W₁ ∘ₗ euler R N : FEnd R N))
    refine ⟨Y₁, W₁, h8, by exact_mod_cast h4, ?_⟩
    rw [← h9]
    abel

end ThimblesProj
