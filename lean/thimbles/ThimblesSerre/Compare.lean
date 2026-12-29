-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProj
import ThimblesSerre.Cohomology

/-!
# The graded modules `S(d)`, `Ω^p(p + d)` in the category of all graded modules

`GrM R N` (library `ThimblesProj`) is the category of the graded submodules of `S ⊗ ⋀V` with a shift of the grading.

* `toGr : GrM R N ⥤ GrMod R N ∅`: such a module `M` as a functor on the degrees; the value at `k` is the part of degree
  `-k`, that is the forms in `M` with coefficients of degree `-k + d`;
* `toGrFullyFaithful`: `toGr` is fully faithful;
* `lineIso`: `toGr S(a) ≅ S(a)`, where the right side is the module of the monomials with exponents `≥ 0`.
-/

universe u

open CategoryTheory Limits Opposite MvPolynomial Thimbles ThimblesProj
open scoped TensorProduct

namespace ThimblesSerre

variable {R : Type u} [CommRing R] {N : ℕ}

/-! ### Monomials -/

/-- The exponents as natural numbers. -/
noncomputable def expo (v : Fin N → ℤ) : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun l => (v l).toNat

lemma expo_apply (v : Fin N → ℤ) (l : Fin N) : expo v l = (v l).toNat := rfl

variable (R) in
/-- The monomial `x^v`, for `v ≥ 0`. -/
noncomputable def xpow (v : Fin N → ℤ) : Pol R N := monomial (expo v) 1

lemma xpow_zero : xpow R (0 : Fin N → ℤ) = 1 := by
  have h : expo (0 : Fin N → ℤ) = 0 := Finsupp.ext fun l => rfl
  rw [xpow, h]; rfl

lemma xpow_add {v w : Fin N → ℤ} (hv : ∀ l, 0 ≤ v l) (hw : ∀ l, 0 ≤ w l) : xpow R (v + w) = xpow R v * xpow R w := by
  have h : expo (v + w) = expo v + expo w := Finsupp.ext fun l => Int.toNat_add (hv l) (hw l)
  rw [xpow, h, xpow, xpow, monomial_mul_monomial, one_mul]

lemma xpow_single (i : Fin N) (n : ℕ) : xpow R (Pi.single i (n : ℤ)) = X i ^ n := by
  have h : expo (Pi.single i (n : ℤ)) = Finsupp.single i n := Finsupp.ext fun l => by
    by_cases hl : l = i
    · subst hl; rw [expo_apply, Pi.single_eq_same, Finsupp.single_eq_same, Int.toNat_natCast]
    · rw [expo_apply, Pi.single_eq_of_ne hl, Finsupp.single_eq_of_ne hl]; rfl
  rw [xpow, h, X_pow_eq_monomial]

lemma degree_expo {v : Fin N → ℤ} (hv : ∀ l, 0 ≤ v l) : ((expo v).degree : ℤ) = ∑ l, v l := by
  rw [Finsupp.degree_eq_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun l _ => Int.toNat_of_nonneg (hv l)

lemma smul_mem_frmDeg {m : ℕ} {f : Pol R N} (hf : f.IsHomogeneous m) {n : ℤ} {α : Frm R N} (h : α ∈ frmDeg R N n) :
    f • α ∈ frmDeg R N (m + n) := by
  rw [frmDeg] at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, g, a, hk, hg, rfl⟩ := hx
    refine Submodule.subset_span ⟨m + k, f * g, a, by push_cast; rw [hk], hf.mul hg, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul]
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ c hx

lemma xpow_isHomogeneous (v : Fin N → ℤ) : (xpow R v).IsHomogeneous (expo v).degree :=
  isHomogeneous_monomial _ rfl

/-! ### The functor -/

/-- The part of `M` where the coefficients have the degree `n`. -/
noncomputable def part (M : GrM R N) (n : ℤ) : Submodule R (Frm R N) := M.M.restrictScalars R ⊓ frmDeg R N n

lemma xpow_smul_mem (M : GrM R N) {j k : Idx.{u} N ∅} (f : j ⟶ k) {α : Frm R N} (h : α ∈ part M (-k.k + M.d)) :
    xpow R (Idx.Hom.v f) • α ∈ part M (-j.k + M.d) := by
  refine ⟨M.M.smul_mem _ h.1, ?_⟩
  have h1 := smul_mem_frmDeg (xpow_isHomogeneous (R := R) (Idx.Hom.v f)) h.2
  rw [degree_expo fun l => Idx.Hom.nonneg f l (Set.notMem_empty l), Idx.Hom.sum_v f] at h1
  rwa [show k.k - j.k + (-k.k + M.d) = -j.k + M.d by ring] at h1

/-- A graded submodule of `S ⊗ ⋀V` as a functor on the degrees. -/
noncomputable def grObj (M : GrM R N) : GrMod R N ∅ where
  obj k := ModuleCat.of R (part M (-k.unop.k + M.d))
  map {k j} f := ModuleCat.ofHom (((LinearMap.lsmul (Pol R N) (Frm R N) (xpow R (Idx.Hom.v f.unop))).restrictScalars R).restrict
    fun _ hα => xpow_smul_mem M f.unop hα)
  map_id k := ModuleCat.hom_ext (LinearMap.ext fun α => Subtype.ext (by
    change xpow R (0 : Fin N → ℤ) • α.1 = α.1
    rw [xpow_zero, one_smul]))
  map_comp {k j l} f g := ModuleCat.hom_ext (LinearMap.ext fun α => Subtype.ext (by
    change xpow R (Idx.Hom.v g.unop + Idx.Hom.v f.unop) • α.1 = xpow R (Idx.Hom.v g.unop) • xpow R (Idx.Hom.v f.unop) • α.1
    rw [xpow_add (fun l => Idx.Hom.nonneg _ l (Set.notMem_empty l)) (fun l => Idx.Hom.nonneg _ l (Set.notMem_empty l)),
      mul_smul]))

/-- **The graded modules of the library `ThimblesProj` as functors on the degrees.** -/
noncomputable def toGr (R : Type u) [CommRing R] (N : ℕ) : GrM R N ⥤ GrMod R N ∅ where
  obj M := grObj M
  map {_ M'} f :=
    { app := fun k => ModuleCat.ofHom
        { toFun := fun α => ⟨(f.1 ⟨α.1, α.2.1⟩ : M'.M), (f.1 ⟨α.1, α.2.1⟩).2, f.2 (-k.unop.k) ⟨α.1, α.2.1⟩ α.2.2⟩
          map_add' := fun α β => Subtype.ext
            (congrArg (fun x : M'.M => (x : Frm R N)) (map_add f.1 ⟨α.1, α.2.1⟩ ⟨β.1, β.2.1⟩))
          map_smul' := fun c α => Subtype.ext
            (congrArg (fun x : M'.M => (x : Frm R N)) (LinearMap.map_smul_of_tower f.1 c ⟨α.1, α.2.1⟩)) }
      naturality := fun _ _ g => ModuleCat.hom_ext (LinearMap.ext fun α => Subtype.ext
        (congrArg (fun x : M'.M => (x : Frm R N)) (map_smul f.1 (xpow R (Idx.Hom.v g.unop)) ⟨α.1, α.2.1⟩))) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The form of an element. -/
def frm {M : GrM R N} {k : (Idx.{u} N ∅)ᵒᵖ} (α : ((toGr R N).obj M).obj k) : Frm R N := (show part M (-k.unop.k + M.d) from α).1

lemma frm_mem {M : GrM R N} {k : (Idx.{u} N ∅)ᵒᵖ} (α : ((toGr R N).obj M).obj k) : frm α ∈ M.M :=
  (show part M (-k.unop.k + M.d) from α).2.1

lemma frm_deg {M : GrM R N} {k : (Idx.{u} N ∅)ᵒᵖ} (α : ((toGr R N).obj M).obj k) : frm α ∈ frmDeg R N (-k.unop.k + M.d) :=
  (show part M (-k.unop.k + M.d) from α).2.2

lemma frm_ext {M : GrM R N} {k : (Idx.{u} N ∅)ᵒᵖ} {α β : ((toGr R N).obj M).obj k} (h : frm α = frm β) : α = β := Subtype.ext h

/-- An element of `(toGr R N).obj M`. -/
def mkElt {M : GrM R N} (k : (Idx.{u} N ∅)ᵒᵖ) (α : Frm R N) (h : α ∈ M.M) (h' : α ∈ frmDeg R N (-k.unop.k + M.d)) :
    ((toGr R N).obj M).obj k := (⟨α, h, h'⟩ : part M (-k.unop.k + M.d))

lemma frm_map (M : GrM R N) {j k : Idx.{u} N ∅} (f : j ⟶ k) (α : ((toGr R N).obj M).obj (op k)) :
    frm (((toGr R N).obj M).map f.op α) = xpow R (Idx.Hom.v f) • frm α := rfl

lemma frm_toGr {M M' : GrM R N} (f : M ⟶ M') {k : (Idx.{u} N ∅)ᵒᵖ} (α : ((toGr R N).obj M).obj k) :
    frm (((toGr R N).map f).app k α) = ((f.1 ⟨frm α, frm_mem α⟩ : M'.M) : Frm R N) := rfl

instance : (toGr R N).Additive where
  map_add {_ _ _ _} := rfl

instance : (toGr R N).Linear R where
  map_smul {_ _} _ _ := rfl

lemma frm_add {M : GrM R N} {k : (Idx.{u} N ∅)ᵒᵖ} (α β : ((toGr R N).obj M).obj k) : frm (α + β) = frm α + frm β := rfl

lemma frm_zero {M : GrM R N} {k : (Idx.{u} N ∅)ᵒᵖ} : frm (0 : ((toGr R N).obj M).obj k) = 0 := rfl

lemma frm_smul {M : GrM R N} {k : (Idx.{u} N ∅)ᵒᵖ} (c : R) (α : ((toGr R N).obj M).obj k) : frm (c • α) = c • frm α := rfl

lemma frm_sum {M : GrM R N} {k : (Idx.{u} N ∅)ᵒᵖ} {ι : Type*} (s : Finset ι) (α : ι → ((toGr R N).obj M).obj k) :
    frm (∑ i ∈ s, α i) = ∑ i ∈ s, frm (α i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact frm_zero
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, frm_add, ih]

/-! ### Homogeneous parts -/

lemma hc_of_mem {m m' : ℕ} {α : Frm R N} (h : α ∈ frmDeg R N m') : hc R N m α = if m = m' then α else 0 := by
  rw [mem_frmDeg] at h
  refine (fb R N).repr.injective (Finsupp.ext fun J => ?_)
  rw [repr_hc, homogeneousComponent_of_mem (h J)]
  split <;> simp

variable (R N) in
/-- The part of degree `n ∈ ℤ` of a form. -/
noncomputable def hcZ (n : ℤ) : Frm R N →ₗ[R] Frm R N := if 0 ≤ n then hc R N n.toNat else 0

lemma hcZ_mem (n : ℤ) (α : Frm R N) : hcZ R N n α ∈ frmDeg R N n := by
  rw [hcZ]
  split
  · next h =>
    have := hc_mem_frmDeg n.toNat α
    rwa [Int.toNat_of_nonneg h] at this
  · exact Submodule.zero_mem _

lemma hcZ_mem_M (M : GrM R N) (n : ℤ) {α : Frm R N} (h : α ∈ M.M) : hcZ R N n α ∈ M.M := by
  rw [hcZ]
  split
  · exact M.homog _ _ h
  · exact Submodule.zero_mem _

lemma eq_zero_of_neg {n : ℤ} (hn : n < 0) {α : Frm R N} (h : α ∈ frmDeg R N n) : α = 0 := by
  rwa [frmDeg_neg hn] at h

lemma hcZ_of_mem {n : ℤ} {α : Frm R N} (h : α ∈ frmDeg R N n) (m : ℤ) : hcZ R N m α = if m = n then α else 0 := by
  by_cases hn : n < 0
  · rw [eq_zero_of_neg hn h, map_zero, ite_self]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hn)
    rw [hcZ]
    split
    · next hm =>
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [Int.toNat_natCast, hc_of_mem h]
      simp only [Nat.cast_inj]
    · next hm => rw [ite_eq_right (by omega)]; rfl

/-- A statement on the elements of `M` that is additive holds if it holds for the homogeneous elements. -/
lemma homog_induction {M : GrM R N} {P : ∀ α ∈ M.M, Prop} (h0 : P 0 (Submodule.zero_mem _))
    (hadd : ∀ α hα β hβ, P α hα → P β hβ → P (α + β) (Submodule.add_mem _ hα hβ))
    (hh : ∀ (n : ℤ) α hα, α ∈ frmDeg R N n → P α hα) (α : Frm R N) (hα : α ∈ M.M) : P α hα := by
  obtain ⟨D, hD⟩ := exists_sum_hc α
  have h1 : ∀ D' : ℕ, ∃ h : ∑ m ∈ Finset.range D', hc R N m α ∈ M.M, P _ h := by
    intro D'
    induction D' with
    | zero => rw [Finset.range_zero, Finset.sum_empty]; exact ⟨_, h0⟩
    | succ D' ih =>
      rw [Finset.sum_range_succ]
      obtain ⟨h2, h3⟩ := ih
      exact ⟨_, hadd _ h2 _ (M.homog D' α hα) h3 (hh D' _ _ (hc_mem_frmDeg D' α))⟩
  obtain ⟨h2, h3⟩ := h1 D
  revert h2 h3
  rw [← hD]
  exact fun _ h => h

/-- Only finitely many homogeneous parts are not `0`. -/
lemma hcZ_finite (α : Frm R N) : {n : ℤ | hcZ R N n α ≠ 0}.Finite := by
  have h1 : ∀ α ∈ (⟨⊤, 0, fun _ _ _ => trivial⟩ : GrM R N).M, {n : ℤ | hcZ R N n α ≠ 0}.Finite := by
    refine homog_induction (P := fun α _ => {n : ℤ | hcZ R N n α ≠ 0}.Finite) ?_ (fun α _ β _ h h' => ?_)
      (fun n α _ h => ?_)
    · simp
    · refine (h.union h').subset fun n hn => ?_
      by_contra h2
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h2
      exact hn (by rw [map_add, h2.1, h2.2, add_zero])
    · refine (Set.finite_singleton n).subset fun m hm => ?_
      by_contra h2
      have h3 : ¬ m = n := h2
      exact hm (by rw [hcZ_of_mem h, ite_eq_right h3])
  exact h1 α trivial

/-- The homomorphisms of degree `0` commute with the homogeneous parts. -/
lemma hcZ_hom {M M' : GrM R N} (f : M ⟶ M') (n : ℤ) (α : M.M) :
    (f.1 ⟨hcZ R N (n + M.d) α, hcZ_mem_M M _ α.2⟩ : Frm R N) = hcZ R N (n + M'.d) (f.1 α : M'.M) := by
  obtain ⟨α, hα⟩ := α
  refine homog_induction (M := M) (P := fun α hα => (f.1 ⟨hcZ R N (n + M.d) α, hcZ_mem_M M _ hα⟩ : Frm R N) =
    hcZ R N (n + M'.d) (f.1 ⟨α, hα⟩ : M'.M)) ?_ (fun α hα β hβ h h' => ?_) (fun m α hα h => ?_) α hα
  · have h1 : (⟨hcZ R N (n + M.d) 0, hcZ_mem_M M _ (Submodule.zero_mem _)⟩ : M.M) = 0 := Subtype.ext (map_zero _)
    have h2 : (⟨0, Submodule.zero_mem _⟩ : M.M) = 0 := rfl
    rw [h1, h2, map_zero, Submodule.coe_zero, map_zero]
  · have h1 : (⟨hcZ R N (n + M.d) (α + β), hcZ_mem_M M _ (Submodule.add_mem _ hα hβ)⟩ : M.M) =
        ⟨hcZ R N (n + M.d) α, hcZ_mem_M M _ hα⟩ + ⟨hcZ R N (n + M.d) β, hcZ_mem_M M _ hβ⟩ := Subtype.ext (map_add _ _ _)
    have h2 : (⟨α + β, Submodule.add_mem _ hα hβ⟩ : M.M) = ⟨α, hα⟩ + ⟨β, hβ⟩ := rfl
    rw [h1, h2, map_add, map_add, Submodule.coe_add, Submodule.coe_add, map_add, h, h']
  · have h1 : (f.1 ⟨α, hα⟩ : Frm R N) ∈ frmDeg R N (m - M.d + M'.d) :=
      f.2 (m - M.d) ⟨α, hα⟩ (by rw [sub_add_cancel]; exact h)
    rw [hcZ_of_mem h1]
    by_cases hm : n + M.d = m
    · rw [ite_eq_left (by omega)]
      exact congrArg (fun x : M.M => (f.1 x : Frm R N)) (Subtype.ext (by
        change hcZ R N (n + M.d) α = α
        rw [hcZ_of_mem h, ite_eq_left hm]))
    · rw [ite_eq_right (by omega)]
      have h2 : (⟨hcZ R N (n + M.d) α, hcZ_mem_M M _ hα⟩ : M.M) = 0 := Subtype.ext (by
        change hcZ R N (n + M.d) α = 0
        rw [hcZ_of_mem h, ite_eq_right hm])
      rw [h2, map_zero, Submodule.coe_zero]

end ThimblesSerre
