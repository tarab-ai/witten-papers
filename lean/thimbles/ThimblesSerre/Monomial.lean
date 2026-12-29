-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesSerre.Torsion

/-!
# Graded modules spanned by Laurent monomials

For a set `A` of exponents `v : Fin N → ℤ` that is convex for the monomials of `R[x_l][x_l⁻¹, l ∈ I]` (`Cvx I A`),
`mon R I A h b` is the graded module of the (formal) combinations of the Laurent monomials `x^v`, `v ∈ A`; the monomial
`x^m` maps `x^v` to `x^(v+m)` if `v + m ∈ A` and to `0` otherwise.  The grading is shifted by `b`.

* `SetH j`: `v l < 0` for `l < j`, `v l ≥ 0` for `l ≥ j`.  So `SetH 0` gives the polynomial ring `S(b)`; the module of `SetH j`
  is the local cohomology `H^j` of `S(b)` at `(x_l, l < j)`;
* `SetM j`: the same without a condition on `v j`; this is a module over `R[x_l][x_j⁻¹]`;
* `chain_shortExact`: `0 → H_j → M_j → H_(j+1) → 0` is exact;
* `tors_last`: `H_N` is a torsion module; its part of degree `d` is `0` for `d > -N` (`last_eq_zero`).
* `projective_monP`: `S(a)` is a projective graded module; it is free on the generator `one` (`ofElt`, `hom_ext_one`).
-/

universe u

open CategoryTheory Limits Opposite

namespace ThimblesSerre

section
variable {N : ℕ} (R : Type u) [CommRing R]

/-- The functions on the exponents with support in `A` and in the degree `d`. -/
def monSub (A : Set (Fin N → ℤ)) (d : ℤ) : Submodule R ((Fin N → ℤ) → R) where
  carrier := {φ | ∀ v, ¬ (v ∈ A ∧ ∑ l, v l = d) → φ v = 0}
  add_mem' h h' v hv := by rw [Pi.add_apply, h v hv, h' v hv, add_zero]
  zero_mem' v _ := rfl
  smul_mem' c φ h v hv := by rw [Pi.smul_apply, h v hv, smul_zero]

/-- `A` is convex for the monomials with exponents `≥ 0` outside `I`. -/
def Cvx (I : Set (Fin N)) (A : Set (Fin N → ℤ)) : Prop :=
  ∀ v m m' : Fin N → ℤ, (∀ l, l ∉ I → 0 ≤ m l) → (∀ l, l ∉ I → 0 ≤ m' l) → v ∈ A → v + m + m' ∈ A → v + m ∈ A

open Classical in
/-- The multiplication by `x^m`. -/
noncomputable def mulMon (A : Set (Fin N → ℤ)) (m : Fin N → ℤ) : ((Fin N → ℤ) → R) →ₗ[R] ((Fin N → ℤ) → R) where
  toFun φ v := if v ∈ A then φ (v - m) else 0
  map_add' φ ψ := funext fun v => by
    by_cases h : v ∈ A
    · simp only [Pi.add_apply, ite_eq_left h]
    · simp only [Pi.add_apply, ite_eq_right h, add_zero]
  map_smul' c φ := funext fun v => by
    by_cases h : v ∈ A
    · simp only [Pi.smul_apply, ite_eq_left h, RingHom.id_apply]
    · simp only [Pi.smul_apply, ite_eq_right h, smul_zero]

variable {R}

lemma mulMon_of_mem {A : Set (Fin N → ℤ)} (m : Fin N → ℤ) (φ : (Fin N → ℤ) → R) {v : Fin N → ℤ} (h : v ∈ A) :
    mulMon R A m φ v = φ (v - m) := ite_eq_left h

lemma mulMon_of_notMem {A : Set (Fin N → ℤ)} (m : Fin N → ℤ) (φ : (Fin N → ℤ) → R) {v : Fin N → ℤ} (h : v ∉ A) :
    mulMon R A m φ v = 0 := ite_eq_right h

lemma mulMon_mem {A : Set (Fin N → ℤ)} {m : Fin N → ℤ} {d d' : ℤ} (h : d + ∑ l, m l = d') {φ : (Fin N → ℤ) → R}
    (hφ : φ ∈ monSub R A d) : mulMon R A m φ ∈ monSub R A d' := by
  intro v hv
  by_cases h1 : v ∈ A
  · rw [mulMon_of_mem m φ h1]
    refine hφ _ fun h2 => hv ⟨h1, ?_⟩
    have h3 := h2.2
    simp only [Pi.sub_apply, Finset.sum_sub_distrib] at h3
    linarith
  · exact mulMon_of_notMem m φ h1

variable (R)

/-- **The graded module of the Laurent monomials `x^v`, `v ∈ A`**, over `R[x_l][x_l⁻¹, l ∈ I]`, shifted by `b`. -/
noncomputable def mon (I : Set (Fin N)) (A : Set (Fin N → ℤ)) (h : Cvx I A) (b : ℤ) : GrMod R N I where
  obj k := ModuleCat.of R (monSub R A (b - k.unop.k))
  map {k j} f := ModuleCat.ofHom ((mulMon R A (Idx.Hom.v f.unop)).restrict fun φ hφ =>
    mulMon_mem (by rw [Idx.Hom.sum_v f.unop]; ring) hφ)
  map_id k := ModuleCat.hom_ext (LinearMap.ext fun φ => Subtype.ext (funext fun v => by
    change mulMon R A 0 φ.1 v = φ.1 v
    by_cases hv : v ∈ A
    · rw [mulMon_of_mem _ _ hv, sub_zero]
    · rw [mulMon_of_notMem _ _ hv, φ.2 v fun h1 => hv h1.1]))
  map_comp {k j l} f g := ModuleCat.hom_ext (LinearMap.ext fun φ => Subtype.ext (funext fun v => by
    change mulMon R A (Idx.Hom.v g.unop + Idx.Hom.v f.unop) φ.1 v =
      mulMon R A (Idx.Hom.v g.unop) (mulMon R A (Idx.Hom.v f.unop) φ.1) v
    by_cases hv : v ∈ A
    · rw [mulMon_of_mem _ _ hv, mulMon_of_mem _ _ hv]
      by_cases hv' : v - Idx.Hom.v g.unop ∈ A
      · rw [mulMon_of_mem _ _ hv', sub_sub]
      · rw [mulMon_of_notMem _ _ hv', ← sub_sub, sub_right_comm]
        refine φ.2 _ fun h1 => hv' ?_
        have h2 := h (v - Idx.Hom.v f.unop - Idx.Hom.v g.unop) (Idx.Hom.v f.unop) (Idx.Hom.v g.unop)
          (Idx.Hom.nonneg f.unop) (Idx.Hom.nonneg g.unop) (by rw [sub_right_comm] at h1 ⊢; exact h1.1)
          (by convert hv using 1; abel)
        convert h2 using 1
        abel
    · rw [mulMon_of_notMem _ _ hv, mulMon_of_notMem _ _ hv]))

variable {R}

/-- The coefficients. -/
def coef {I : Set (Fin N)} {A : Set (Fin N → ℤ)} {h : Cvx I A} {b : ℤ} {k : (Idx.{u} N I)ᵒᵖ} (φ : (mon R I A h b).obj k) :
    (Fin N → ℤ) → R := (show monSub R A (b - k.unop.k) from φ).1

lemma mon_ext {I : Set (Fin N)} {A : Set (Fin N → ℤ)} {h : Cvx I A} {b : ℤ} {k : (Idx.{u} N I)ᵒᵖ}
    {φ ψ : (mon R I A h b).obj k} (e : coef φ = coef ψ) : φ = ψ := Subtype.ext e

lemma mon_map_apply {I : Set (Fin N)} {A : Set (Fin N → ℤ)} (h : Cvx I A) (b : ℤ) {j k : Idx.{u} N I} (f : j ⟶ k)
    (φ : (mon R I A h b).obj (op k)) :
    coef ((mon R I A h b).map f.op φ) = mulMon R A (Idx.Hom.v f) (coef φ) := rfl

section
variable {A B : Set (Fin N → ℤ)} (hA : Cvx ∅ A) (hB : Cvx ∅ B) (hAB : A ⊆ B)

/-- The inclusion, if `A ⊆ B` is stable under the monomials. -/
def monIncl (hup : ∀ v m : Fin N → ℤ, (∀ l, 0 ≤ m l) → v ∈ A → v + m ∈ B → v + m ∈ A) (b : ℤ) :
    mon R ∅ A hA b ⟶ mon R ∅ B hB b where
  app k := ModuleCat.ofHom (Submodule.inclusion fun φ hφ v hv => hφ v fun h1 => hv ⟨hAB h1.1, h1.2⟩)
  naturality k j f := ModuleCat.hom_ext (LinearMap.ext fun φ => Subtype.ext (funext fun v => by
    change mulMon R A (Idx.Hom.v f.unop) φ.1 v = mulMon R B (Idx.Hom.v f.unop) φ.1 v
    by_cases hv : v ∈ A
    · rw [mulMon_of_mem _ _ hv, mulMon_of_mem _ _ (hAB hv)]
    · rw [mulMon_of_notMem _ _ hv]
      by_cases hv' : v ∈ B
      · rw [mulMon_of_mem _ _ hv']
        refine (φ.2 _ fun h1 => hv ?_).symm
        have := hup (v - Idx.Hom.v f.unop) (Idx.Hom.v f.unop) (fun l => Idx.Hom.nonneg f.unop l (Set.notMem_empty l)) h1.1
        rw [sub_add_cancel] at this
        exact this hv'
      · rw [mulMon_of_notMem _ _ hv']))

variable (R A) in
open Classical in
/-- The restriction of the support to `A`. -/
noncomputable def cut : ((Fin N → ℤ) → R) →ₗ[R] ((Fin N → ℤ) → R) where
  toFun φ v := if v ∈ A then φ v else 0
  map_add' φ ψ := funext fun v => by
    by_cases h : v ∈ A
    · simp only [Pi.add_apply, ite_eq_left h]
    · simp only [Pi.add_apply, ite_eq_right h, add_zero]
  map_smul' c φ := funext fun v => by
    by_cases h : v ∈ A
    · simp only [Pi.smul_apply, ite_eq_left h, RingHom.id_apply]
    · simp only [Pi.smul_apply, ite_eq_right h, smul_zero]

lemma cut_of_mem (φ : (Fin N → ℤ) → R) {v : Fin N → ℤ} (h : v ∈ A) : cut R A φ v = φ v := ite_eq_left h

lemma cut_of_notMem (φ : (Fin N → ℤ) → R) {v : Fin N → ℤ} (h : v ∉ A) : cut R A φ v = 0 := ite_eq_right h

lemma cut_mem {d : ℤ} {φ : (Fin N → ℤ) → R} (hφ : φ ∈ monSub R B d) : cut R A φ ∈ monSub R A d := by
  intro v hv
  by_cases h : v ∈ A
  · rw [cut_of_mem _ h]
    exact hφ v fun h1 => hv ⟨h, h1.2⟩
  · exact cut_of_notMem _ h

/-- The projection, if the complement of `A` in `B` is stable under the monomials. -/
noncomputable def monProj (hdown : ∀ v m : Fin N → ℤ, (∀ l, 0 ≤ m l) → v ∈ B → v + m ∈ A → v ∈ A) (b : ℤ) :
    mon R ∅ B hB b ⟶ mon R ∅ A hA b where
  app k := ModuleCat.ofHom ((cut R A).restrict fun φ hφ => cut_mem hφ)
  naturality k j f := ModuleCat.hom_ext (LinearMap.ext fun φ => Subtype.ext (funext fun v => by
    change cut R A (mulMon R B (Idx.Hom.v f.unop) φ.1) v = mulMon R A (Idx.Hom.v f.unop) (cut R A φ.1) v
    by_cases hv : v ∈ A
    · rw [cut_of_mem _ hv, mulMon_of_mem _ _ hv, mulMon_of_mem _ _ (hAB hv)]
      by_cases hv' : v - Idx.Hom.v f.unop ∈ A
      · rw [cut_of_mem _ hv']
      · rw [cut_of_notMem _ hv']
        refine φ.2 _ fun h1 => hv' ?_
        exact hdown _ (Idx.Hom.v f.unop) (fun l => Idx.Hom.nonneg f.unop l (Set.notMem_empty l)) h1.1
          (by rw [sub_add_cancel]; exact hv)
    · rw [cut_of_notMem _ hv, mulMon_of_notMem _ _ hv]))

end

/-! ### The chain of the modules `H_j` and `M_j` -/

/-- `v l < 0` for `l < j` and `v l ≥ 0` for `l ≥ j`. -/
def SetH (N j : ℕ) : Set (Fin N → ℤ) := {v | ∀ l : Fin N, (l.val < j → v l < 0) ∧ (j ≤ l.val → 0 ≤ v l)}

/-- `v l < 0` for `l < j` and `v l ≥ 0` for `l > j`. -/
def SetM (j : Fin N) : Set (Fin N → ℤ) := {v | ∀ l : Fin N, (l < j → v l < 0) ∧ (j < l → 0 ≤ v l)}

lemma cvx_SetH (j : ℕ) : Cvx ∅ (SetH N j) := by
  intro v m m' hm hm' hv hv' l
  have h1 := hm l (Set.notMem_empty l)
  have h2 := hm' l (Set.notMem_empty l)
  have h3 := hv l
  have h4 := hv' l
  simp only [Pi.add_apply] at h4 ⊢
  exact ⟨fun h => by have := h4.1 h; omega, fun h => by have := h3.2 h; omega⟩

lemma cvx_SetM (j : Fin N) : Cvx {j} (SetM j) := by
  intro v m m' hm hm' hv hv' l
  have h3 := hv l
  have h4 := hv' l
  simp only [Pi.add_apply] at h4 ⊢
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h4.1 h
    have := hm' l (by simpa using h.ne)
    omega
  · have := h3.2 h
    have := hm l (by simpa using h.ne')
    omega

lemma cvx_SetM_empty (j : Fin N) : Cvx ∅ (SetM j) := fun v m m' hm hm' =>
  cvx_SetM j v m m' (fun l _ => hm l (Set.notMem_empty l)) (fun l _ => hm' l (Set.notMem_empty l))

lemma SetH_subset (j : Fin N) : SetH N j ⊆ SetM j := fun _ hv l => ⟨(hv l).1, fun h => (hv l).2 (le_of_lt h)⟩

lemma SetH_succ_subset (j : Fin N) : SetH N (j + 1) ⊆ SetM j := fun _ hv l =>
  ⟨fun h => (hv l).1 (Nat.lt_succ_of_lt h), fun h => (hv l).2 h⟩

lemma mem_SetH_iff {j : Fin N} {v : Fin N → ℤ} : v ∈ SetH N j ↔ v ∈ SetM j ∧ 0 ≤ v j := by
  refine ⟨fun h => ⟨SetH_subset j h, (h j).2 le_rfl⟩, fun h l => ⟨(h.1 l).1, fun h1 => ?_⟩⟩
  rcases eq_or_lt_of_le h1 with h2 | h2
  · rw [← Fin.ext h2]; exact h.2
  · exact (h.1 l).2 h2

lemma mem_SetH_succ_iff {j : Fin N} {v : Fin N → ℤ} : v ∈ SetH N (j + 1) ↔ v ∈ SetM j ∧ v j < 0 := by
  refine ⟨fun h => ⟨SetH_succ_subset j h, (h j).1 (Nat.lt_succ_self _)⟩, fun h l => ⟨fun h1 => ?_, (h.1 l).2⟩⟩
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp h1) with h2 | h2
  · rw [Fin.ext h2]; exact h.2
  · exact (h.1 l).1 h2

variable (R)

/-- The module `H_j`; `H_0 = S(b)`. -/
noncomputable abbrev modH (N j : ℕ) (b : ℤ) : GrMod R N ∅ := mon R ∅ (SetH N j) (cvx_SetH j) b

/-- The module `M_j` over `R[x_l][x_j⁻¹]`. -/
noncomputable abbrev modM (j : Fin N) (b : ℤ) : GrMod R N {j} := mon R {j} (SetM j) (cvx_SetM j) b

/-- `H_j → M_j`. -/
def inM (j : Fin N) (b : ℤ) : modH R N j b ⟶ (res R {j}).obj (modM R j b) :=
  monIncl (cvx_SetH j) (cvx_SetM_empty j) (SetH_subset j) (fun _ _ hm hv hv' =>
    mem_SetH_iff.mpr ⟨hv', add_nonneg (mem_SetH_iff.mp hv).2 (hm j)⟩) b

/-- `M_j → H_(j+1)`. -/
noncomputable def outM (j : Fin N) (b : ℤ) : (res R {j}).obj (modM R j b) ⟶ modH R N (j + 1) b :=
  monProj (cvx_SetH (j + 1)) (cvx_SetM_empty j) (SetH_succ_subset j) (fun _ _ hm hv hv' =>
    mem_SetH_succ_iff.mpr ⟨hv, lt_of_le_of_lt (le_add_of_nonneg_right (hm j)) (mem_SetH_succ_iff.mp hv').2⟩) b

variable {R}

lemma inM_outM (j : Fin N) (b : ℤ) : inM R j b ≫ outM R j b = 0 := by
  refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun φ => Subtype.ext (funext fun v => ?_)))
  change cut R (SetH N (j + 1)) φ.1 v = 0
  by_cases h : v ∈ SetH N (j + 1)
  · rw [cut_of_mem _ h]
    exact φ.2 v fun h1 => absurd (mem_SetH_succ_iff.mp h).2 (not_lt.mpr (mem_SetH_iff.mp h1.1).2)
  · exact cut_of_notMem _ h

/-- **The sequence `0 → H_j → M_j → H_(j+1) → 0` is exact.** -/
lemma chain_shortExact (j : Fin N) (b : ℤ) :
    (ShortComplex.mk (inM R j b) (outM R j b) (inM_outM j b)).ShortExact where
  exact := by
    rw [GrMod.exact_iff]
    intro k (y : monSub R (SetM j) (b - k.unop.k)) hy
    have h1 : cut R (SetH N (j + 1)) y.1 = 0 := congrArg Subtype.val hy
    refine ⟨(⟨y.1, fun v hv => ?_⟩ : monSub R (SetH N j) (b - k.unop.k)), rfl⟩
    by_cases h2 : v ∈ SetH N (j + 1)
    · rw [← cut_of_mem y.1 h2, h1]; rfl
    · refine y.2 v fun h3 => hv ⟨mem_SetH_iff.mpr ⟨h3.1, ?_⟩, h3.2⟩
      by_contra h4
      exact h2 (mem_SetH_succ_iff.mpr ⟨h3.1, not_le.mp h4⟩)
  mono_f := (GrMod.mono_iff _).mpr fun k (φ ψ : monSub R (SetH N j) (b - k.unop.k)) h =>
    Subtype.ext (congrArg (coef (R := R) (h := cvx_SetM j) (k := (Idx.incl {j}).op.obj k)) h)
  epi_g := (GrMod.epi_iff _).mpr fun k (y : monSub R (SetH N (j + 1)) (b - k.unop.k)) => by
    refine ⟨(⟨y.1, fun v hv => y.2 v fun h => hv ⟨SetH_succ_subset j h.1, h.2⟩⟩ : monSub R (SetM j) (b - k.unop.k)),
      Subtype.ext (funext fun v => ?_)⟩
    change cut R (SetH N (j + 1)) y.1 v = y.1 v
    by_cases h : v ∈ SetH N (j + 1)
    · exact cut_of_mem _ h
    · rw [cut_of_notMem _ h, y.2 v fun h1 => h h1.1]

lemma last_sum_le {v : Fin N → ℤ} (hv : v ∈ SetH N N) : ∑ l, v l ≤ -(N : ℤ) := by
  have h1 : ∑ l, v l ≤ ∑ _l : Fin N, (-1 : ℤ) := Finset.sum_le_sum fun l _ => by have := (hv l).1 l.2; omega
  simpa using h1

/-- `H_N` is `0` in the degrees `> -N`. -/
lemma last_eq_zero (b : ℤ) {k : Idx.{u} N ∅} (hk : -(N : ℤ) < b - k.k) (x : (modH R N N b).obj (op k)) : x = 0 := by
  refine Subtype.ext (funext fun v => x.2 v fun h => ?_)
  have h1 := last_sum_le h.1
  have h2 := h.2
  change _ = b - k.k at h2
  omega

/-- **`H_N` is a torsion module.** -/
lemma tors_last (b : ℤ) : Tors R N (modH R N N b) := by
  intro k x i
  refine ⟨(k.k - b).toNat, mon_ext ?_⟩
  refine (mon_map_apply (cvx_SetH N) b (Idx.pw i _ k) x).trans (funext fun v => ?_)
  by_cases hv : v ∈ SetH N N
  · rw [mulMon_of_mem _ _ hv]
    refine x.2 _ fun h => ?_
    have h2 := h.2
    change _ = b - k.k at h2
    have h3 : ∑ l, (v - Idx.Hom.v (Idx.pw i (k.k - b).toNat k)) l = ∑ l, v l - (k.k - b).toNat := by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, Idx.pw_v, Finset.sum_pi_single']
      simp
    have h4 := last_sum_le hv
    have h5 : 0 < N := i.pos
    omega
  · exact mulMon_of_notMem _ _ hv

/-! ### `S(a)` is projective -/

variable (R)

/-- The generator of `S(a)`. -/
noncomputable def one (N : ℕ) (a : ℤ) : (modH R N 0 a).obj (op ⟨a⟩) :=
  (⟨Pi.single 0 1, fun v hv => by
    refine Pi.single_eq_of_ne (fun h => hv ?_) _
    subst h
    exact ⟨fun l => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => le_rfl⟩, by simp⟩⟩ : monSub R (SetH N 0) (a - a))

instance (j k : Idx.{u} N ∅) : Finite (j ⟶ k) := by
  have h : Function.Injective fun f : j ⟶ k => fun l : Fin N =>
      (⟨Idx.Hom.v f l, Set.mem_Icc.mpr ⟨Idx.Hom.nonneg f l (Set.notMem_empty l), by
        rw [← Idx.Hom.sum_v f]
        exact Finset.single_le_sum (f := Idx.Hom.v f) (fun i _ => Idx.Hom.nonneg f i (Set.notMem_empty i))
          (Finset.mem_univ l)⟩⟩ : Set.Icc (0 : ℤ) (k.k - j.k)) := fun f g h =>
    Idx.hom_ext (funext fun l => congrArg Subtype.val (congrFun h l))
  exact Finite.of_injective _ h

noncomputable instance (j k : Idx.{u} N ∅) : Fintype (j ⟶ k) := Fintype.ofFinite _

variable {R}

/-- An exponent of `S(a)` in the degree of `k` is a morphism `k ⟶ a`. -/
def expHom {a : ℤ} {k : Idx.{u} N ∅} {v : Fin N → ℤ} (h : v ∈ SetH N 0 ∧ ∑ l, v l = a - k.k) : k ⟶ (⟨a⟩ : Idx.{u} N ∅) :=
  ⟨v, h.2, fun l _ => (h.1 l).2 (Nat.zero_le _)⟩

lemma one_map {a : ℤ} {k : Idx.{u} N ∅} (f : k ⟶ (⟨a⟩ : Idx.{u} N ∅)) :
    coef ((modH R N 0 a).map f.op (one R N a)) = Pi.single (Idx.Hom.v f) (1 : R) := by
  refine (mon_map_apply (cvx_SetH 0) a f (one R N a)).trans (funext fun v => ?_)
  by_cases hv : v ∈ SetH N 0
  · rw [mulMon_of_mem _ _ hv]
    change (Pi.single 0 1 : (Fin N → ℤ) → R) (v - Idx.Hom.v f) = _
    by_cases h : v = Idx.Hom.v f
    · subst h; rw [sub_self, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (sub_ne_zero.mpr h)]
  · rw [mulMon_of_notMem _ _ hv, Pi.single_eq_of_ne]
    rintro rfl
    exact hv fun l => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => Idx.Hom.nonneg f l (Set.notMem_empty l)⟩

/-- Every element of `S(a)` is a combination of monomials. -/
lemma eq_sum_one {a : ℤ} {k : Idx.{u} N ∅} (φ : monSub R (SetH N 0) (a - k.k)) :
    (φ : (modH R N 0 a).obj (op k)) =
      ∑ f : k ⟶ (⟨a⟩ : Idx.{u} N ∅), φ.1 (Idx.Hom.v f) • (modH R N 0 a).map f.op (one R N a) := by
  refine Subtype.ext (funext fun v => ?_)
  have h0 : ∀ (s : Finset (k ⟶ (⟨a⟩ : Idx.{u} N ∅))) (F : (k ⟶ (⟨a⟩ : Idx.{u} N ∅)) → monSub R (SetH N 0) (a - k.k)),
      (∑ f ∈ s, F f).1 v = ∑ f ∈ s, (F f).1 v := fun s F => by
    rw [Submodule.coe_sum, Finset.sum_apply]
  refine Eq.trans ?_ (h0 _ fun f => φ.1 (Idx.Hom.v f) • (modH R N 0 a).map f.op (one R N a)).symm
  have h1 : ∀ f : k ⟶ (⟨a⟩ : Idx.{u} N ∅),
      ((φ.1 (Idx.Hom.v f) • (modH R N 0 a).map f.op (one R N a) : monSub R (SetH N 0) (a - k.k)).1 v) =
        φ.1 (Idx.Hom.v f) * (Pi.single (Idx.Hom.v f) 1 : (Fin N → ℤ) → R) v := fun f => by
    rw [← one_map]; rfl
  rw [Finset.sum_congr rfl fun f _ => h1 f]
  by_cases hv : v ∈ SetH N 0 ∧ ∑ l, v l = a - k.k
  · rw [Finset.sum_eq_single (expHom hv)]
    · change _ = φ.1 v * (Pi.single v 1 : (Fin N → ℤ) → R) v
      rw [Pi.single_eq_same, mul_one]
    · intro f _ hf
      rw [Pi.single_eq_of_ne (fun h : v = Idx.Hom.v f => hf (Idx.hom_ext h.symm)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [φ.2 v hv]
    refine (Finset.sum_eq_zero fun f _ => ?_).symm
    rw [Pi.single_eq_of_ne, mul_zero]
    rintro rfl
    exact hv ⟨fun l => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => Idx.Hom.nonneg f l (Set.notMem_empty l)⟩,
      Idx.Hom.sum_v f⟩

/-- A morphism from `S(a)` is determined by its value on the generator. -/
lemma hom_ext_one {a : ℤ} {M : GrMod R N ∅} {f g : modH R N 0 a ⟶ M} (h : f.app _ (one R N a) = g.app _ (one R N a)) :
    f = g := by
  refine NatTrans.ext (funext fun k => ?_)
  induction k using Opposite.rec with | _ k
  refine ModuleCat.hom_ext (LinearMap.ext fun φ => ?_)
  change f.app _ φ = g.app _ φ
  rw [eq_sum_one φ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, map_smul, GrMod.naturality, GrMod.naturality, h]

/-- **Every element of degree `-a` of `M` is the image of the generator** of `S(a)`. -/
noncomputable def ofElt {a : ℤ} {M : GrMod R N ∅} (y : M.obj (op ⟨a⟩)) : modH R N 0 a ⟶ M where
  app k := ModuleCat.ofHom (∑ f : k.unop ⟶ (⟨a⟩ : Idx.{u} N ∅),
    ((LinearMap.proj (Idx.Hom.v f)).comp (Submodule.subtype (monSub R (SetH N 0) (a - k.unop.k)))).smulRight (M.map f.op y))
  naturality k j g := by
    induction k using Opposite.rec with | _ k
    induction j using Opposite.rec with | _ j
    refine ModuleCat.hom_ext (LinearMap.ext fun φ => ?_)
    have h1 : ∀ (i : Idx.{u} N ∅) (ψ : monSub R (SetH N 0) (a - i.k)),
        (∑ f : i ⟶ (⟨a⟩ : Idx.{u} N ∅), ((LinearMap.proj (Idx.Hom.v f)).comp
          (Submodule.subtype (monSub R (SetH N 0) (a - i.k)))).smulRight (M.map f.op y)) ψ =
        ∑ f : i ⟶ (⟨a⟩ : Idx.{u} N ∅), ψ.1 (Idx.Hom.v f) • M.map f.op y := fun i ψ => by
      rw [LinearMap.sum_apply]; rfl
    refine (h1 j ⟨mulMon R (SetH N 0) (Idx.Hom.v g.unop) φ.1, _⟩).trans ?_
    refine Eq.trans ?_ (congrArg (M.map g) (h1 k φ)).symm
    rw [map_sum]
    refine (Fintype.sum_of_injective (fun f : k ⟶ (⟨a⟩ : Idx.{u} N ∅) => g.unop ≫ f) (fun f f' h => ?_) _ _
      (fun f hf => ?_) (fun f => ?_)).symm
    · exact Idx.hom_ext (add_left_cancel (congrArg Idx.Hom.v h : Idx.Hom.v g.unop + _ = Idx.Hom.v g.unop + _))
    · change mulMon R (SetH N 0) (Idx.Hom.v g.unop) φ.1 (Idx.Hom.v f) • _ = _
      rw [mulMon_of_mem _ _ (fun l => ⟨fun h => absurd h (Nat.not_lt_zero _),
        fun _ => Idx.Hom.nonneg f l (Set.notMem_empty l)⟩), φ.2 _ fun h => hf ⟨expHom h, Idx.hom_ext ?_⟩, zero_smul]
      change Idx.Hom.v g.unop + (Idx.Hom.v f - Idx.Hom.v g.unop) = _
      abel
    · change M.map g (φ.1 (Idx.Hom.v f) • M.map f.op y) = mulMon R (SetH N 0) (Idx.Hom.v g.unop) φ.1 (Idx.Hom.v g.unop + Idx.Hom.v f) • _
      rw [map_smul, mulMon_of_mem _ _ (fun l => ⟨fun h => absurd h (Nat.not_lt_zero _),
        fun _ => add_nonneg (Idx.Hom.nonneg g.unop l (Set.notMem_empty l)) (Idx.Hom.nonneg f l (Set.notMem_empty l))⟩),
        add_sub_cancel_left]
      exact congrArg _ (GrMod.map_map M g.unop f y)

lemma ofElt_apply {a : ℤ} {M : GrMod R N ∅} (y : M.obj (op ⟨a⟩)) {k : Idx.{u} N ∅} (φ : (modH R N 0 a).obj (op k)) :
    (ofElt y).app _ φ = ∑ f : k ⟶ (⟨a⟩ : Idx.{u} N ∅), coef φ (Idx.Hom.v f) • M.map f.op y := by
  refine (LinearMap.sum_apply (M := monSub R (SetH N 0) (a - k.k)) Finset.univ _ _).trans ?_
  rfl

lemma ofElt_one {a : ℤ} {M : GrMod R N ∅} (y : M.obj (op ⟨a⟩)) : (ofElt y).app _ (one R N a) = y := by
  rw [ofElt_apply, Finset.sum_eq_single (𝟙 _)]
  · change (Pi.single 0 1 : (Fin N → ℤ) → R) 0 • M.map (𝟙 _) y = y
    rw [Pi.single_eq_same, one_smul, M.map_id]
    rfl
  · intro f _ hf
    change (Pi.single 0 1 : (Fin N → ℤ) → R) (Idx.Hom.v f) • M.map f.op y = 0
    rw [Pi.single_eq_of_ne (fun h : Idx.Hom.v f = 0 => hf (Idx.hom_ext h)), zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **`S(a)` is a projective graded module.** -/
instance projective_monP (a : ℤ) : Projective (modH R N 0 a) where
  factors {E X} f e _ := by
    obtain ⟨y, hy⟩ := (GrMod.epi_iff e).mp inferInstance _ (f.app _ (one R N a))
    refine ⟨ofElt y, hom_ext_one ?_⟩
    change e.app _ ((ofElt y).app _ (one R N a)) = _
    rw [ofElt_one, hy]

end

end ThimblesSerre
