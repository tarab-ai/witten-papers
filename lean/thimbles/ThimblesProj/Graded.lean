-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProj.Finest

/-!
# The graded modules `S(j)` and `Ω^p(p+k)`, and the homomorphisms between them

`S = R[x₀, …, x_(N-1)]`.

* `frmExt p = S ⊗ ⋀^p V`, `frmDeg n`: the forms with coefficients of degree `n ∈ ℤ`;
* `Zm p`: the kernel of the Euler contraction on `S ⊗ ⋀^p V`.  With the grading shifted by `d`
  this is the graded module of the sheaf `Ω^p(p + d)`; for `p = 0` it is `S(d)`;
* `GHom M d M' e`, `GH p d q e`: the `S`-linear maps `M → M'` and `Zm p → Zm q` of degree `0` for the gradings shifted by `d`
  and `e`;
* `koszul_exact`: `Zm p` is the image of `S ⊗ ⋀^(p+1) V` for `p ≥ 1`.
-/

universe u

open MvPolynomial Thimbles
open scoped TensorProduct

namespace ThimblesProj

section defs
variable (R : Type u) [CommRing R] (N : ℕ)

/-- `S ⊗ ⋀^p V`. -/
noncomputable def frmExt (p : ℕ) : Submodule (Pol R N) (Frm R N) :=
  (⋀[R]^p (Fin N → R)).baseChange (Pol R N)

/-- The forms with homogeneous coefficients of degree `n`; it is `0` if `n < 0`. -/
noncomputable def frmDeg (n : ℤ) : Submodule R (Frm R N) :=
  Submodule.span R {t | ∃ (m : ℕ) (f : Pol R N) (a : EA R N),
    (m : ℤ) = n ∧ f.IsHomogeneous m ∧ t = f ⊗ₜ a}

/-- The kernel of the contraction with the Euler field, `S ⊗ ⋀^p V → S ⊗ ⋀^(p-1) V`. -/
noncomputable def Zm (p : ℕ) : Submodule (Pol R N) (Frm R N) :=
  frmExt R N p ⊓ LinearMap.ker (euler R N)

/-- The `S`-linear maps `M → M'` of degree `0`, for submodules `M`, `M'` of `S ⊗ ⋀V`, where the
part of degree `n` of `M` consists of the forms in `M` with coefficients of degree `n + d`, and the
part of degree `n` of `M'` of the forms in `M'` with coefficients of degree `n + e`. -/
noncomputable def GHom {R : Type u} [CommRing R] {N : ℕ} (M : Submodule (Pol R N) (Frm R N)) (d : ℤ)
    (M' : Submodule (Pol R N) (Frm R N)) (e : ℤ) : Submodule R (M →ₗ[Pol R N] M') where
  carrier := {φ | ∀ (n : ℤ) (α : M), (α : Frm R N) ∈ frmDeg R N (n + d) →
    (φ α : Frm R N) ∈ frmDeg R N (n + e)}
  add_mem' h h' n α hα := Submodule.add_mem _ (h n α hα) (h' n α hα)
  zero_mem' _ _ _ := Submodule.zero_mem _
  smul_mem' c _ h n α hα := Submodule.smul_mem _ c (h n α hα)

/-- The homomorphisms of degree `0` from `Zm p`, shifted by `d`, to `Zm q`, shifted by `e`. -/
noncomputable abbrev GH (p : ℕ) (d : ℤ) (q : ℕ) (e : ℤ) :
    Submodule R (Zm R N p →ₗ[Pol R N] Zm R N q) := GHom (Zm R N p) d (Zm R N q) e

end defs

variable {R : Type u} [CommRing R] {N : ℕ}

/-! ### Coordinates -/

lemma mem_frmExt {p : ℕ} {α : Frm R N} :
    α ∈ frmExt R N p ↔ ∀ J : Finset (Fin N), J.card ≠ p → (fb R N).repr α J = 0 := by
  constructor
  · intro h J hJ
    rw [frmExt, Submodule.baseChange_eq_span] at h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [TensorProduct.mk_apply, fb_repr_tmul, (mem_exteriorPower_iff _).mp ha J hJ, map_zero, mul_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, add_apply, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, smul_apply, hx, smul_zero]
  · intro h
    rw [← (fb R N).sum_repr α]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases hJ : J.card = p
    · subst hJ
      rw [fb_apply]
      exact Submodule.smul_mem _ _ (Submodule.tmul_mem_baseChange_of_mem _ (eb_mem J))
    · rw [h J hJ, zero_smul]
      exact Submodule.zero_mem _

lemma mem_frmDeg {m : ℕ} {α : Frm R N} :
    α ∈ frmDeg R N m ↔ ∀ J, ((fb R N).repr α J).IsHomogeneous m := by
  constructor
  · intro h J
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m', f, a, hm, hf, rfl⟩ := hx
      obtain rfl : m' = m := by exact_mod_cast hm
      rw [fb_repr_tmul, mul_comm]
      exact hf.C_mul _
    | zero => simpa using isHomogeneous_zero _ _ _
    | add x y _ _ hx hy => rw [map_add, add_apply]; exact hx.add hy
    | smul c x _ hx =>
      rw [← C_smul_frm, map_smul, smul_apply, smul_eq_mul]
      exact hx.C_mul _
  · intro h
    rw [← (fb R N).sum_repr α]
    refine Submodule.sum_mem _ fun J _ => Submodule.subset_span ⟨m, _, eb R N J, rfl, h J, ?_⟩
    rw [fb_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

lemma frmDeg_neg {n : ℤ} (hn : n < 0) : frmDeg R N n = ⊥ := by
  rw [frmDeg, Submodule.span_eq_bot]
  rintro _ ⟨m, _, _, hm, _⟩
  omega

lemma hg_iff {p m : ℕ} {α : Frm R N} : Hg p m α ↔ α ∈ frmExt R N p ∧ α ∈ frmDeg R N m := by
  rw [mem_frmExt, mem_frmDeg]
  exact ⟨fun h => ⟨fun J hJ => h.tgt J (by exact_mod_cast hJ), h.hom⟩,
    fun h => ⟨h.2, fun J hJ => h.1 J (by exact_mod_cast hJ)⟩⟩

lemma euler_mem_frmExt {p : ℕ} {α : Frm R N} (h : α ∈ frmExt R N (p + 1)) :
    euler R N α ∈ frmExt R N p := by
  rw [mem_frmExt] at h ⊢
  intro J hJ
  rw [repr_euler]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [h, mul_zero, smul_zero]
  rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]
  omega

lemma euler_mem_Zm {p : ℕ} {α : Frm R N} (h : α ∈ frmExt R N (p + 1)) : euler R N α ∈ Zm R N p :=
  ⟨euler_mem_frmExt h, euler_euler α⟩

lemma euler_mem_frmDeg {m : ℕ} {α : Frm R N} (h : α ∈ frmDeg R N m) :
    euler R N α ∈ frmDeg R N (m + 1 : ℕ) := by
  rw [mem_frmDeg] at h ⊢
  intro J
  rw [repr_euler]
  refine IsHomogeneous.sum _ _ _ fun i _ => smul_isHomogeneous _ ?_
  rw [add_comm]
  exact (isHomogeneous_X R i).mul (h _)

/-! ### Exactness of the Koszul complex -/

/-- **Exactness of the Koszul complex**, homogeneous version: a form in `S_(m+1) ⊗ ⋀^p` with Euler
contraction `0` is the Euler contraction of a form in `S_m ⊗ ⋀^(p+1)`.  Any `p ≥ 0`. -/
theorem koszul_exact_deg {p m : ℕ} {α : Frm R N} (h : α ∈ frmExt R N p)
    (hd : α ∈ frmDeg R N (m + 1 : ℕ)) (h0 : euler R N α = 0) :
    ∃ β ∈ frmExt R N (p + 1), β ∈ frmDeg R N m ∧ euler R N β = α := by
  rw [mem_frmExt] at h
  rw [mem_frmDeg] at hd
  obtain ⟨η, h1, h2, h3⟩ := kos_exact hd fun J => by rw [← repr_euler, h0]; simp
  have hr : ∀ J, (fb R N).repr ((fb R N).equivFun.symm η) J = η J := fun J => by
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  refine ⟨(fb R N).equivFun.symm η, ?_, ?_, ?_⟩
  · rw [mem_frmExt]
    exact fun J hJ => by rw [hr, h2 p h J hJ]
  · rw [mem_frmDeg]
    exact fun J => by rw [hr]; exact h1 J
  · refine (fb R N).repr.injective (Finsupp.ext fun J => ?_)
    rw [repr_euler, ← h3 J]
    congr 1
    funext K
    exact hr K

/-- A form with constant coefficients in `⋀^p`, `p ≥ 1`, whose Euler contraction is `0`, is `0`. -/
theorem koszul_exact_const {p : ℕ} (hp : p ≠ 0) {α : Frm R N} (h : α ∈ frmExt R N p)
    (hd : α ∈ frmDeg R N (0 : ℕ)) (h0 : euler R N α = 0) : α = 0 := by
  rw [mem_frmExt] at h
  rw [mem_frmDeg] at hd
  have h1 := kos_inj hd (fun J => by rw [← repr_euler, h0]; simp) (h ∅ (by simpa using hp.symm))
  refine (fb R N).repr.injective (Finsupp.ext fun J => ?_)
  rw [congrFun h1 J]
  simp

/-- The homogeneous part of degree `m` of a form. -/
noncomputable def hc (R : Type u) [CommRing R] (N m : ℕ) : Frm R N →ₗ[R] Frm R N :=
  (homogeneousComponent m).rTensor (EA R N)

lemma repr_hc (m : ℕ) (α : Frm R N) (J : Finset (Fin N)) :
    (fb R N).repr (hc R N m α) J = homogeneousComponent m ((fb R N).repr α J) := by
  induction α using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, add_apply, hx, hy]
  | tmul f a =>
    rw [hc, LinearMap.rTensor_tmul, fb_repr_tmul, fb_repr_tmul, mul_comm, mul_comm f, C_mul',
      C_mul', map_smul]

lemma hc_X_mul (m : ℕ) (i : Fin N) (f : Pol R N) :
    homogeneousComponent (m + 1) (X i * f) = X i * homogeneousComponent m f := by
  classical
  ext μ
  rw [coeff_homogeneousComponent, coeff_X_mul', coeff_X_mul', coeff_homogeneousComponent]
  by_cases hi : i ∈ μ.support
  · rw [ite_eq_left hi, ite_eq_left hi]
    have h1 : μ - Finsupp.single i 1 + Finsupp.single i 1 = μ := by
      refine tsub_add_cancel_of_le ?_
      rw [Finsupp.single_le_iff]
      rw [Finsupp.mem_support_iff] at hi
      omega
    have h2 := congrArg Finsupp.degree h1
    rw [map_add, Finsupp.degree_single] at h2
    refine if_congr ?_ rfl rfl
    omega
  · rw [ite_eq_right hi, ite_eq_right hi]
    simp

lemma euler_hc (m : ℕ) (α : Frm R N) : euler R N (hc R N m α) = hc R N (m + 1) (euler R N α) := by
  induction α using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f a =>
    rw [hc, LinearMap.rTensor_tmul, euler_tmul, euler_tmul, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hc, LinearMap.rTensor_tmul, hc_X_mul]

lemma hc_mem_frmDeg (m : ℕ) (α : Frm R N) : hc R N m α ∈ frmDeg R N m := by
  rw [mem_frmDeg]
  exact fun J => by rw [repr_hc]; exact homogeneousComponent_isHomogeneous _ _

lemma hc_mem_frmExt {p : ℕ} (m : ℕ) {α : Frm R N} (h : α ∈ frmExt R N p) :
    hc R N m α ∈ frmExt R N p := by
  rw [mem_frmExt] at h ⊢
  exact fun J hJ => by rw [repr_hc, h J hJ, map_zero]

/-- A form is the sum of its homogeneous parts. -/
lemma exists_sum_hc (α : Frm R N) : ∃ D : ℕ, α = ∑ m ∈ Finset.range D, hc R N m α := by
  refine ⟨(Finset.univ.sup fun J => ((fb R N).repr α J).totalDegree) + 1, ?_⟩
  refine (fb R N).repr.injective (Finsupp.ext fun J => ?_)
  rw [map_sum, sum_apply]
  simp only [repr_hc]
  set f := (fb R N).repr α J with hf
  conv_lhs => rw [← sum_homogeneousComponent f]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ ?_)) fun m _ hm => ?_
  · exact Finset.le_sup (f := fun J => ((fb R N).repr α J).totalDegree) (Finset.mem_univ J)
  · refine homogeneousComponent_eq_zero _ _ ?_
    simpa [Nat.lt_succ_iff] using hm

/-- **Exactness of the Koszul complex**: for `p ≥ 1` every form in `S ⊗ ⋀^p` with Euler contraction
`0` is the Euler contraction of a form in `S ⊗ ⋀^(p+1)`. -/
theorem koszul_exact {p : ℕ} (hp : p ≠ 0) {α : Frm R N} (h : α ∈ frmExt R N p)
    (h0 : euler R N α = 0) : ∃ β ∈ frmExt R N (p + 1), euler R N β = α := by
  obtain ⟨D, hD⟩ := exists_sum_hc α
  have h1 : ∀ m, ∃ β ∈ frmExt R N (p + 1), euler R N β = hc R N m α := by
    intro m
    have h2 : euler R N (hc R N m α) = 0 := by rw [euler_hc, h0, map_zero]
    cases m with
    | zero =>
      exact ⟨0, Submodule.zero_mem _, by
        rw [koszul_exact_const hp (hc_mem_frmExt 0 h) (hc_mem_frmDeg 0 α) h2, map_zero]⟩
    | succ m =>
      obtain ⟨β, h3, -, h4⟩ := koszul_exact_deg (hc_mem_frmExt (m + 1) h) (hc_mem_frmDeg _ α) h2
      exact ⟨β, h3, h4⟩
  choose β h2 h3 using h1
  refine ⟨∑ m ∈ Finset.range D, β m, Submodule.sum_mem _ fun m _ => h2 m, ?_⟩
  rw [map_sum]
  simp only [h3]
  exact hD.symm

end ThimblesProj
