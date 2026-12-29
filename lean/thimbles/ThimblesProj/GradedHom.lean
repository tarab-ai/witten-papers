-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProj.Graded

/-!
# Every homomorphism of the graded modules is given by a matrix of polynomials

* `gh_source_zero`: a homomorphism from `S(d)` is given by the image of `1`;
* `gh_zero_of_lt`, `gh_lift`: a homomorphism `φ : Zm p → Zm q` of degree `0`, `p ≥ 1`, is `0` if
  `e < d`, and for `e = d + m` it extends to a map `S ⊗ ⋀^p → S ⊗ ⋀^q` with coefficients in `S_m`.
-/

universe u

open MvPolynomial Thimbles
open scoped TensorProduct

namespace ThimblesProj

variable {R : Type u} [CommRing R] {N : ℕ}

/-- The coefficient of `1 ∈ ⋀^0 V`. -/
noncomputable def proj0 (R : Type u) [CommRing R] (N : ℕ) : Frm R N →ₗ[Pol R N] Pol R N :=
  (fb R N).coord ∅

lemma proj0_smul_one {α : Frm R N} (h : α ∈ frmExt R N 0) : proj0 R N α • fb R N ∅ = α := by
  rw [mem_frmExt] at h
  conv_rhs => rw [← (fb R N).sum_repr α]
  rw [Finset.sum_eq_single ∅]
  · rfl
  · intro J _ hJ
    rw [h J (by simpa using hJ), zero_smul]
  · simp

lemma fb_mem_frmExt (I : Finset (Fin N)) : fb R N I ∈ frmExt R N I.card := by
  rw [fb_apply]
  exact Submodule.tmul_mem_baseChange_of_mem _ (eb_mem I)

lemma fb_mem_frmDeg (I : Finset (Fin N)) : fb R N I ∈ frmDeg R N (0 : ℕ) := by
  rw [fb_apply]
  exact Submodule.subset_span ⟨0, 1, _, rfl, isHomogeneous_one _ _, rfl⟩

lemma euler_eq_zero_of_mem_zero {α : Frm R N} (h : α ∈ frmExt R N 0) : euler R N α = 0 := by
  rw [← proj0_smul_one h, map_smul, euler_fb, Finset.sum_empty, smul_zero]

/-- `Zm 0` is all of `S ⊗ ⋀^0 = S`. -/
lemma Zm_zero : Zm R N 0 = frmExt R N 0 :=
  inf_eq_left.mpr fun _ h => euler_eq_zero_of_mem_zero h

lemma fb_empty_mem : fb R N ∅ ∈ Zm R N 0 := by
  rw [Zm_zero]
  exact fb_mem_frmExt ∅

/-- A homomorphism from `S(d)` is given by the image of `1`, an element of degree `e - d`. -/
theorem gh_source_zero {d : ℤ} {q : ℕ} {e : ℤ} {φ : Zm R N 0 →ₗ[Pol R N] Zm R N q}
    (hφ : φ ∈ GH R N 0 d q e) :
    ∃ κ ∈ Zm R N q, κ ∈ frmDeg R N (e - d) ∧
      ∀ α : Zm R N 0, (φ α : Frm R N) = proj0 R N α • κ := by
  refine ⟨φ ⟨fb R N ∅, fb_empty_mem⟩, (φ _).2, ?_, fun α => ?_⟩
  · have := hφ (-d) ⟨fb R N ∅, fb_empty_mem⟩ (by
      rw [neg_add_cancel]
      exact fb_mem_frmDeg ∅)
    rwa [neg_add_eq_sub] at this
  · have h1 : α = proj0 R N α • (⟨fb R N ∅, fb_empty_mem⟩ : Zm R N 0) := by
      refine Subtype.ext ?_
      rw [Submodule.coe_smul]
      exact (proj0_smul_one (Zm_zero (R := R) (N := N) ▸ α.2)).symm
    conv_lhs => rw [h1, map_smul, Submodule.coe_smul]

/-- The map `S ⊗ ⋀^(p+1) → S ⊗ ⋀^q`, `β ↦ φ (euler β)`. -/
private lemma exists_psi {p q : ℕ} (φ : Zm R N p →ₗ[Pol R N] Zm R N q) :
    ∃ ψ : FEnd R N, (∀ (β : Frm R N) (hβ : β ∈ frmExt R N (p + 1)),
      ψ β = φ ⟨euler R N β, euler_mem_Zm hβ⟩) ∧ ∀ I, I.card ≠ p + 1 → ψ (fb R N I) = 0 := by
  classical
  let ψ : FEnd R N := (fb R N).constr (Pol R N) fun I =>
    if h : I.card = p + 1 then
      (φ ⟨euler R N (fb R N I), euler_mem_Zm (h ▸ fb_mem_frmExt I)⟩ : Frm R N) else 0
  have h1 : ∀ I, ψ (fb R N I) = if h : I.card = p + 1 then
      (φ ⟨euler R N (fb R N I), euler_mem_Zm (h ▸ fb_mem_frmExt I)⟩ : Frm R N) else 0 :=
    fun I => (fb R N).constr_basis _ _ I
  refine ⟨ψ, fun β hβ => ?_, fun I hI => by rw [h1, dite_eq_right hI]⟩
  have hβ' := mem_frmExt.mp hβ
  have h2 : (⟨euler R N β, euler_mem_Zm hβ⟩ : Zm R N p) = ∑ I, if h : I.card = p + 1 then
      (fb R N).repr β I • (⟨euler R N (fb R N I), euler_mem_Zm (h ▸ fb_mem_frmExt I)⟩ : Zm R N p)
      else 0 := by
    refine Subtype.ext ((congrArg (euler R N) ((fb R N).sum_repr β).symm).trans ?_)
    rw [Submodule.coe_sum, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases h : I.card = p + 1
    · rw [dite_eq_left h, map_smul, Submodule.coe_smul]
    · rw [dite_eq_right h, hβ' I h, zero_smul, map_zero, Submodule.coe_zero]
  rw [h2, map_sum, Submodule.coe_sum]
  conv_lhs => rw [← (fb R N).sum_repr β]
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_smul, h1]
  by_cases h : I.card = p + 1
  · rw [dite_eq_left h, dite_eq_left h, map_smul, Submodule.coe_smul]
  · rw [dite_eq_right h, dite_eq_right h, map_zero, smul_zero, Submodule.coe_zero]

/-- Two homomorphisms from `Zm p`, `p ≥ 1`, are equal if they agree on Euler contractions. -/
lemma eq_of_euler {p : ℕ} (hp : p ≠ 0) (α : Zm R N p) :
    ∃ (β : Frm R N) (hβ : β ∈ frmExt R N (p + 1)), α = ⟨euler R N β, euler_mem_Zm hβ⟩ := by
  obtain ⟨β, h1, h2⟩ := koszul_exact hp α.2.1 (LinearMap.mem_ker.mp α.2.2)
  exact ⟨β, h1, Subtype.ext h2.symm⟩

private lemma psi_props {p q : ℕ} {d e : ℤ} {φ : Zm R N p →ₗ[Pol R N] Zm R N q}
    (hφ : φ ∈ GH R N p d q e) {ψ : FEnd R N}
    (h1 : ∀ (β : Frm R N) (hβ : β ∈ frmExt R N (p + 1)),
      ψ β = φ ⟨euler R N β, euler_mem_Zm hβ⟩)
    (h2 : ∀ I, I.card ≠ p + 1 → ψ (fb R N I) = 0) :
    ψ ∘ₗ euler R N = 0 ∧ (∀ I, ψ (fb R N I) ∈ frmDeg R N (e - d + 1)) ∧
      ∀ I, ψ (fb R N I) ∈ frmExt R N q := by
  refine ⟨(fb R N).ext fun I => ?_, fun I => ?_, fun I => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.zero_apply]
    by_cases hI : I.card = p + 1 + 1
    · have h3 : euler R N (fb R N I) ∈ frmExt R N (p + 1) :=
        euler_mem_frmExt (hI ▸ fb_mem_frmExt I)
      rw [h1 _ h3]
      have h4 : (⟨euler R N (euler R N (fb R N I)), euler_mem_Zm h3⟩ : Zm R N p) = 0 :=
        Subtype.ext (euler_euler _)
      rw [h4, map_zero, Submodule.coe_zero]
    · rw [euler_fb, map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [map_smul, h2, smul_zero]
      have := Finset.card_erase_add_one hi
      omega
  · by_cases hI : I.card = p + 1
    · rw [h1 _ (hI ▸ fb_mem_frmExt I)]
      have := hφ (1 - d) ⟨euler R N (fb R N I), euler_mem_Zm (hI ▸ fb_mem_frmExt I)⟩ (by
        rw [sub_add_cancel]
        exact euler_mem_frmDeg (fb_mem_frmDeg I))
      rwa [show 1 - d + e = e - d + 1 by ring] at this
    · rw [h2 I hI]
      exact Submodule.zero_mem _
  · by_cases hI : I.card = p + 1
    · rw [h1 _ (hI ▸ fb_mem_frmExt I)]
      exact (φ _).2.1
    · rw [h2 I hI]
      exact Submodule.zero_mem _

private lemma psi_typ {p q m : ℕ} {ψ : FEnd R N} (h2 : ∀ I, I.card ≠ p + 1 → ψ (fb R N I) = 0)
    (h3 : ∀ I, ψ (fb R N I) ∈ frmDeg R N m) (h4 : ∀ I, ψ (fb R N I) ∈ frmExt R N q) :
    Typ ((p : ℤ) + 1) q m ψ := by
  refine ⟨fun I => mem_frmDeg.mp (h3 I), fun I J hI => ?_, fun I J hJ => ?_⟩
  · rw [ent, h2 I (by omega)]
    simp
  · exact mem_frmExt.mp (h4 I) J (by exact_mod_cast hJ)

/-- For `p ≥ 1` there is no homomorphism `Zm p → Zm q` that lowers the degree. -/
theorem gh_zero_of_lt {p q : ℕ} (hp : p ≠ 0) (hN : p + 1 ≠ N) {d e : ℤ} (hde : e < d)
    {φ : Zm R N p →ₗ[Pol R N] Zm R N q} (hφ : φ ∈ GH R N p d q e) : φ = 0 := by
  obtain ⟨ψ, h1, h2⟩ := exists_psi φ
  obtain ⟨h3, h4, h5⟩ := psi_props hφ h1 h2
  have h6 : ψ = 0 := by
    by_cases h : e - d + 1 = 0
    · rw [h] at h4
      exact exact_right_zero (psi_typ h2 h4 h5) (by exact_mod_cast hN) h3
    · refine (fb R N).ext fun I => ?_
      have := h4 I
      rw [frmDeg_neg (by omega)] at this
      exact this
  refine LinearMap.ext fun α => ?_
  obtain ⟨β, hβ, rfl⟩ := eq_of_euler hp α
  refine Subtype.ext ?_
  rw [← h1 β hβ, h6]
  rfl

/-- For `p ≥ 1` a homomorphism `Zm p → Zm q` that raises the degree by `m` extends to a map
`S ⊗ ⋀^p → S ⊗ ⋀^q` with coefficients of degree `m`. -/
theorem gh_lift {p q m : ℕ} (hp : p ≠ 0) {d e : ℤ} (hde : e = d + m)
    {φ : Zm R N p →ₗ[Pol R N] Zm R N q} (hφ : φ ∈ GH R N p d q e) :
    ∃ Y : FEnd R N, Typ p q m Y ∧ ∀ α : Zm R N p, (φ α : Frm R N) = Y α := by
  obtain ⟨ψ, h1, h2⟩ := exists_psi φ
  obtain ⟨h3, h4, h5⟩ := psi_props hφ h1 h2
  have h6 : e - d + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; omega
  rw [h6] at h4
  obtain ⟨Y, h7, h8⟩ := exact_right (psi_typ h2 h4 h5) h3
  rw [add_sub_cancel_right] at h7
  refine ⟨Y, h7, fun α => ?_⟩
  obtain ⟨β, hβ, rfl⟩ := eq_of_euler hp α
  rw [← h1 β hβ, h8]
  rfl

/-- A map of type `(p, q, m)` that is `0` on `Zm p` is `0` after composition with `euler`. -/
lemma Typ.comp_euler_eq_zero {p q m : ℕ} {Y Z : FEnd R N} (h : Typ p q m Y)
    (h0 : ∀ α ∈ Zm R N p, Z (Y α) = 0) : Z ∘ₗ Y ∘ₗ euler R N = 0 := by
  refine (fb R N).ext fun I => ?_
  rw [LinearMap.zero_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases hI : I.card = p + 1
  · exact h0 _ (euler_mem_Zm (hI ▸ fb_mem_frmExt I))
  · have h1 : (Y ∘ₗ euler R N) (fb R N I) = 0 := by
      refine (fb R N).repr.injective (Finsupp.ext fun J => ?_)
      rw [map_zero]
      exact h.comp_euler.src I J (by omega)
    rw [← LinearMap.comp_apply Y, h1, map_zero]

lemma Typ.mem_frmExt {p q : ℤ} {q' m : ℕ} {Y : FEnd R N} (h : Typ p q m Y) (hq : q = q')
    (α : Frm R N) : Y α ∈ frmExt R N q' := by
  rw [← (fb R N).sum_repr α, map_sum]
  refine Submodule.sum_mem _ fun I _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ (ThimblesProj.mem_frmExt.mpr fun J hJ => h.tgt I J ?_)
  rw [hq]
  exact_mod_cast hJ

/-- Maps with coefficients of degree `m` raise the degree by `m`. -/
lemma Typ.mem_frmDeg {p q : ℤ} {m : ℕ} {Y : FEnd R N} (h : Typ p q m Y) {n : ℤ} {α : Frm R N}
    (hα : α ∈ frmDeg R N n) : Y α ∈ frmDeg R N (n + m) := by
  by_cases hn : n < 0
  · rw [frmDeg_neg hn] at hα
    rw [show α = 0 from hα, map_zero]
    exact Submodule.zero_mem _
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
    rw [ThimblesProj.mem_frmDeg] at hα
    have : ((k : ℤ) + m) = ((k + m : ℕ) : ℤ) := by push_cast; rfl
    rw [this, ThimblesProj.mem_frmDeg]
    intro J
    rw [← (fb R N).sum_repr α, map_sum, map_sum, sum_apply]
    refine IsHomogeneous.sum _ _ _ fun I _ => ?_
    rw [map_smul, map_smul, smul_apply, smul_eq_mul]
    exact (hα I).mul (h.hom I J)

end ThimblesProj
