/-
Context (true and complete): pure mathematics (sheaves of differential forms on manifolds, in
Lean 4). Nothing here concerns cryptography or security.

Claim 3.2, the hypothesis (S1) in its second form. In the paper (S1) says that `R h_* ℝ` on `B ∖ 0`
is the direct sum of its cohomology sheaves `R^k[-k]`, "so the Leray spectral sequence degenerates".
`Scheme.theorem_3_3` uses the conclusion, `LerayDegenerates`. Here this conclusion is proved from a
decomposition of the complex of sheaves `V ↦ Ω^•(h⁻¹ V)` in the derived category of sheaves on `B`
(`lerayDegenerates_of_decomposition`, `lerayDegenerates_tube`).

* `exists_D_eq`, `exists_cycle_lift`: the complex of all cochains with values in exact complexes is
  exact, and cycles lift along a morphism whose cones are exact.
* `exists_cocycle`: the classes that come from a sheaf `S` are leading terms of cocycles. The point
  is that a morphism from `S` to an injective resolution is compatible with all restrictions.
* `exists_sheaf_of_decomposition`: the summand of degree `q`, extended by zero from `W` to `B`, is
  such a sheaf.
* `exists_decomposition_convex`, `lerayDegenerates_convex`: the example, `h = id` and a covering by
  convex sets.
-/
import Geomlib.Sheaves.DeRhamComparison
import Geomlib.Sheaves.DerivedAdjunction
import Geomlib.Sheaves.DirectImageComplex
import Geomlib.Sheaves.Splitting
import LeanBridge.Scheme

open CategoryTheory Opposite TopologicalSpace DerivedCategory Triangulated

universe w w' u

namespace LeanBridge.SchemeSheaf

open LeanCore ModuleSheaf Abelian

section algebra

open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {𝕜 : Type*} [CommRing 𝕜] {𝒩 : Nerve ι}

section exact

variable {M : 𝒩.S → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module 𝕜 (M i)] (Γ : Diagram 𝕜 𝒩 M)

private theorem neg_one_smul_smul {A : Type*} [AddCommGroup A] (n : ℕ) (a : A) :
    ((-1 : ℤ) ^ n) • ((-1 : ℤ) ^ n) • a = a := by
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- The strictly local part of a cochain that is zero below the cardinality `p`. -/
theorem sum_eps_eq_zero {p : ℕ} {v : ∀ i, M i} (hv : ∀ i, #i.1 < p → v i = 0) {j : 𝒩.S}
    (hj : #j.1 ≤ p) : ∑ i, eps i.1 j.1 • Γ.rr i j (v i) = 0 := by
  refine sum_eq_zero fun i _ => ?_
  by_cases h : eps i.1 j.1 = 0
  · rw [h, zero_smul]
  · rw [hv i (by have := eps_card h; omega), map_zero, smul_zero]

/-- **A diagram of exact complexes has an exact total complex**, and this respects the filtration:
a cycle that is zero on the simplices with fewer than `p` vertices is the boundary of a cochain with
the same property. -/
theorem exists_D_eq (hex : ∀ i m, Γ.d i m = 0 → ∃ m', Γ.d i m' = m) (p : ℕ) (z : ∀ i, M i)
    (hz : Γ.D z = 0) (hzp : ∀ i, #i.1 < p → z i = 0) :
    ∃ v, Γ.D v = z ∧ ∀ i, #i.1 < p → v i = 0 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι + 1 ≤ p + k := ⟨Fintype.card ι + 1, by omega⟩
  induction k generalizing p z with
  | zero =>
    refine ⟨0, ?_, fun _ _ => rfl⟩
    rw [map_zero]
    exact funext fun i => (hzp i (by have := i.1.card_le_univ; omega)).symm
  | succ k ih =>
    have h1 (i : 𝒩.S) : ∃ m, #i.1 = p → Γ.d i m = z i := by
      by_cases hi : #i.1 = p
      · have h2 := congrFun hz i
        rw [Diagram.D_apply, sum_eps_eq_zero Γ hzp hi.le, add_zero] at h2
        have h3 := congrArg (((-1 : ℤ) ^ 𝒩.idx.rk i) • ·) h2
        rw [neg_one_smul_smul] at h3
        obtain ⟨m, hm⟩ := hex i _ (h3.trans (smul_zero _))
        exact ⟨m, fun _ => hm⟩
      · exact ⟨0, fun h => (hi h).elim⟩
    choose m hm using h1
    let v₀ (i : 𝒩.S) : M i := if #i.1 = p then ((-1 : ℤ) ^ 𝒩.idx.rk i) • m i else 0
    have hv₀ (i : 𝒩.S) (hi : #i.1 < p) : v₀ i = 0 := ite_eq_right hi.ne
    have h2 (i : 𝒩.S) (hi : #i.1 < p + 1) : (z - Γ.D v₀) i = 0 := by
      rw [Pi.sub_apply, Diagram.D_apply, sum_eps_eq_zero Γ hv₀ (by omega), add_zero]
      obtain hi | hi := (show #i.1 ≤ p by omega).lt_or_eq
      · rw [hzp i hi, hv₀ i hi, map_zero, smul_zero, sub_zero]
      · rw [show v₀ i = _ from ite_eq_left hi, map_zsmul, neg_one_smul_smul, hm i hi, sub_self]
    obtain ⟨v, hv, hvp⟩ := ih (p + 1) (z - Γ.D v₀)
      (by rw [map_sub, hz, ← mul_apply_eq_comp, Γ.D_D, LinearMap.zero_apply, sub_zero]) h2
      (by omega)
    refine ⟨v₀ + v, by rw [map_add, hv, add_sub_cancel], fun i hi => ?_⟩
    rw [Pi.add_apply, hv₀ i hi, hvp i (by omega), add_zero]

end exact

/-! ### The mapping cone -/

variable {A B : 𝒩.S → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module 𝕜 (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Module 𝕜 (B i)] (Γ : Diagram 𝕜 𝒩 A) (Δ : Diagram 𝕜 𝒩 B)
  (g : ∀ i, A i →ₗ[𝕜] B i)

/-- The mapping cone of a morphism of diagrams, with `d (a, b) = (-da, g a + db)`. -/
def cone (hd : ∀ i a, g i (Γ.d i a) = Δ.d i (g i a))
    (hr : ∀ i j h a, g j (Γ.r i j h a) = Δ.r i j h (g i a)) :
    Diagram 𝕜 𝒩 fun i => A i × B i where
  d i := (-(Γ.d i ∘ₗ LinearMap.fst 𝕜 _ _)).prod
    (g i ∘ₗ LinearMap.fst 𝕜 _ _ + Δ.d i ∘ₗ LinearMap.snd 𝕜 _ _)
  dd i x := by
    refine Prod.ext ?_ ?_
    · simp [Γ.dd]
    · simp [Δ.dd, hd]
  r i j h := (Γ.r i j h).prodMap (Δ.r i j h)
  r_d i j h x := by
    refine Prod.ext ?_ ?_
    · simp [Γ.r_d]
    · simp [Δ.r_d, hr]
  r_r i j k h h' x := Prod.ext (Γ.r_r i j k h h' x.1) (Δ.r_r i j k h h' x.2)

/-- **Lifting of cycles.** Let `g` be a morphism of diagrams whose mapping cones are exact. Every
cycle `z` of the second diagram is the image of a cycle `w` of the first one up to a boundary, and
this respects the filtration by the number of the vertices. -/
theorem exists_cycle_lift (hd : ∀ i a, g i (Γ.d i a) = Δ.d i (g i a))
    (hr : ∀ i j h a, g j (Γ.r i j h a) = Δ.r i j h (g i a))
    (hex : ∀ i a b, Γ.d i a = 0 → g i a = Δ.d i b → ∃ a' b', a = Γ.d i a' ∧ b = g i a' + Δ.d i b')
    (p : ℕ) (z : ∀ i, B i) (hz : Δ.D z = 0) (hzp : ∀ i, #i.1 < p → z i = 0) :
    ∃ w v, Γ.D w = 0 ∧ z = (fun i => g i (w i)) + Δ.D v ∧ (∀ i, #i.1 < p → w i = 0) ∧
      ∀ i, #i.1 < p → v i = 0 := by
  classical
  let Λ := cone Γ Δ g hd hr
  have hrr (i j : 𝒩.S) (x : A i × B i) : Λ.rr i j x = (Γ.rr i j x.1, Δ.rr i j x.2) := by
    by_cases h : i < j
    · rw [Diagram.rr_of_lt _ h, Diagram.rr_of_lt _ h, Diagram.rr_of_lt _ h]; rfl
    · simp only [Diagram.rr, h, dite_false, LinearMap.zero_apply]
      rfl
  have hD (x : ∀ i, A i × B i) (j : 𝒩.S) : Λ.D x j =
      (-(((-1 : ℤ) ^ 𝒩.idx.rk j) • Γ.d j (x j).1) + ∑ i, eps i.1 j.1 • Γ.rr i j (x i).1,
        ((-1 : ℤ) ^ 𝒩.idx.rk j) • g j (x j).1 + Δ.D (fun i => (x i).2) j) := by
    rw [Diagram.D_apply, Diagram.D_apply]
    simp only [hrr]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.fst_sum]
      exact congrArg (· + _) (smul_neg ((-1 : ℤ) ^ 𝒩.idx.rk j) (Γ.d j (x j).1))
    · rw [Prod.snd_add, Prod.snd_sum, ← add_assoc]
      exact congrArg (· + _) (smul_add ((-1 : ℤ) ^ 𝒩.idx.rk j) (g j (x j).1) (Δ.d j (x j).2))
  have hΛ (i : 𝒩.S) (m : A i × B i) (hm : Λ.d i m = 0) : ∃ m', Λ.d i m' = m := by
    have h2 := congrArg Prod.fst hm
    have h3 := congrArg Prod.snd hm
    obtain ⟨a', b', ha, hb⟩ := hex i m.1 (-m.2) (neg_eq_zero.1 h2)
      ((eq_neg_of_add_eq_zero_left h3).trans (map_neg _ _).symm)
    refine ⟨(-a', -b'), Prod.ext ?_ ?_⟩
    · exact (congrArg Neg.neg (map_neg (Γ.d i) a')).trans ((neg_neg _).trans ha.symm)
    · refine (congrArg₂ (· + ·) (map_neg (g i) a') (map_neg (Δ.d i) b')).trans ?_
      rw [← neg_add, ← hb, neg_neg]
  have h0 : Λ.D (fun i => (0, z i)) = 0 := by
    refine funext fun j => (hD _ j).trans (Prod.ext ?_ ?_)
    · simp
    · refine (congrArg₂ (· + ·) ?_ (congrFun hz j)).trans (add_zero _)
      exact (congrArg _ (map_zero (g j))).trans (smul_zero _)
  obtain ⟨x, hx, hxp⟩ := exists_D_eq Λ hΛ p _ h0 fun i hi => Prod.ext rfl (hzp i hi)
  have h1 (j : 𝒩.S) := (hD x j).symm.trans (congrFun hx j)
  refine ⟨fun i => ((-1 : ℤ) ^ 𝒩.idx.rk i) • (x i).1, fun i => (x i).2, funext fun j => ?_,
    funext fun j => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have h2 : -(((-1 : ℤ) ^ 𝒩.idx.rk j) • Γ.d j (x j).1) +
        ∑ i, eps i.1 j.1 • Γ.rr i j (x i).1 = 0 := congrArg Prod.fst (h1 j)
    have h3 : ∑ i, eps i.1 j.1 • Γ.rr i j (((-1 : ℤ) ^ 𝒩.idx.rk i) • (x i).1) =
        -(((-1 : ℤ) ^ 𝒩.idx.rk j) • ∑ i, eps i.1 j.1 • Γ.rr i j (x i).1) := by
      rw [smul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : eps i.1 j.1 = 0
      · simp [h]
      · rw [𝒩.eps_rk h, map_zsmul, smul_comm (eps i.1 j.1), pow_succ, mul_neg_one, neg_smul,
          neg_neg]
    rw [Diagram.D_apply, h3, map_zsmul, ← sub_eq_add_neg, ← smul_sub,
      sub_eq_zero.2 (neg_add_eq_zero.1 h2), smul_zero, Pi.zero_apply]
  · refine (congrArg Prod.snd (h1 j)).symm.trans ?_
    rw [Pi.add_apply, map_zsmul]
  · simp [hxp i hi]
  · simp [hxp i hi]

end algebra

/-! ### The sections of a complex of sheaves on the sets of a covering -/

section sections

open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {𝒩 : Nerve ι} {k : Type u} [CommRing k]
  {X : TopCat.{u}} (O : 𝒩.S → Opens X) (hO : ∀ i j, i ≤ j → O j ≤ O i)

section diagram

variable (A : CochainComplex (ModuleSheaf k X) ℤ)

/-- The sections of a complex of sheaves on the sets of a covering, all degrees taken together. -/
noncomputable def secDiagram : Diagram k 𝒩 fun i => ∀ n : ℤ, (A.X n).obj.obj (op (O i)) where
  d i := LinearMap.pi fun n => sectionD A (O i) (n - 1) n ∘ₗ LinearMap.proj (n - 1)
  dd i _ := funext fun _ => sectionD_sectionD (A := A) (O i) _ _ _ _
  r i j h := LinearMap.pi fun n => (A.X n).res (hO i j h.le) ∘ₗ LinearMap.proj n
  r_d i j h _ := funext fun _ => (sectionD_res (hO i j h.le) _ _ _).symm
  r_r _ _ _ _ _ _ := funext fun _ => res_res _ _ _ _

variable {A}

theorem secDiagram_rr (i j : 𝒩.S) (x : ∀ n : ℤ, (A.X n).obj.obj (op (O i))) (n : ℤ) :
    (secDiagram O hO A).rr i j x n =
      if h : i < j then (A.X n).res (hO i j h.le) (x n) else 0 := by
  by_cases h : i < j
  · rw [Diagram.rr_of_lt _ h, dite_eq_left h]; rfl
  · rw [dite_eq_right h, Diagram.rr, dite_eq_right h]; rfl

theorem secDiagram_D (x : ∀ i, ∀ n : ℤ, (A.X n).obj.obj (op (O i))) (j : 𝒩.S) (n : ℤ) :
    (secDiagram O hO A).D x j n =
      ((-1 : ℤ) ^ 𝒩.idx.rk j) • sectionD A (O j) (n - 1) n (x j (n - 1)) +
        ∑ i, eps i.1 j.1 • if h : i < j then (A.X n).res (hO i j h.le) (x i n) else 0 := by
  rw [Diagram.D_apply, Pi.add_apply, Finset.sum_apply]
  refine congrArg₂ _ rfl (sum_congr rfl fun i _ => ?_)
  rw [Pi.smul_apply, secDiagram_rr]

/-- The part of a cochain in one total degree. -/
theorem secDiagram_D_part {x : ∀ i, ∀ n : ℤ, (A.X n).obj.obj (op (O i))}
    (hx : (secDiagram O hO A).D x = 0) (m : ℤ) :
    (secDiagram O hO A).D (fun i n => if (i.1.card : ℤ) + n = m then x i n else 0) = 0 := by
  refine funext fun j => funext fun n => ?_
  have h1 := congrFun (congrFun hx j) n
  rw [secDiagram_D] at h1 ⊢
  by_cases h : (j.1.card : ℤ) + n = m + 1
  · refine Eq.trans (congrArg₂ _ ?_ (sum_congr rfl fun i _ => ?_)) h1
    · rw [ite_eq_left (by omega)]
    · by_cases h2 : eps i.1 j.1 = 0
      · rw [h2, zero_smul, zero_smul]
      · rw [ite_eq_left (by have := eps_card h2; omega)]
  · refine (congrArg₂ (· + ·) ?_ (sum_eq_zero fun i _ => ?_)).trans (add_zero (0 : _))
    · rw [ite_eq_right (by omega), map_zero, smul_zero]
    · by_cases h2 : eps i.1 j.1 = 0
      · rw [h2, zero_smul]
      · rw [ite_eq_right (by have := eps_card h2; omega)]
        simp

/-- A closed section as a cochain in one degree is closed. -/
theorem sectionD_single {V : Opens X} {q : ℤ} (y : closedSections A V q) {m n : ℤ} (h : n = m + 1) :
    sectionD A V m n (Pi.single (M := fun n : ℤ => (A.X n).obj.obj (op V)) q y.1 m) = 0 := by
  subst h
  by_cases h : m = q
  · subst h
    rw [Pi.single_eq_same]
    exact y.2
  · rw [Pi.single_eq_of_ne h, map_zero]

end diagram

/-- The morphism of diagrams of a morphism of complexes. -/
noncomputable def secMap {A B : CochainComplex (ModuleSheaf k X) ℤ} (φ : A ⟶ B) (V : Opens X) :
    (∀ n : ℤ, (A.X n).obj.obj (op V)) →ₗ[k] ∀ n : ℤ, (B.X n).obj.obj (op V) :=
  LinearMap.pi fun n => ((φ.f n).hom.app (op V)).hom ∘ₗ LinearMap.proj n

/-- For acyclic sheaves the mapping cone of a quasi-isomorphism is exact on the sections. -/
theorem secMap_exact {A B : CochainComplex (ModuleSheaf k X) ℤ} (φ : A ⟶ B) [QuasiIso φ] (a b : ℤ)
    [A.IsStrictlyGE a] [B.IsStrictlyGE b] {V : Opens X}
    (hA : ∀ p, IsExtAcyclic.{u} ((free k X).obj V) (A.X p))
    (hB : ∀ p, IsExtAcyclic.{u} ((free k X).obj V) (B.X p))
    (x : ∀ n : ℤ, (A.X n).obj.obj (op V)) (y : ∀ n : ℤ, (B.X n).obj.obj (op V))
    (hx : ∀ n, sectionD A V (n - 1) n (x (n - 1)) = 0)
    (hxy : ∀ n, (φ.f n).hom.app (op V) (x n) = sectionD B V (n - 1) n (y (n - 1))) :
    ∃ (x' : ∀ n : ℤ, (A.X n).obj.obj (op V)) (y' : ∀ n : ℤ, (B.X n).obj.obj (op V)),
      (∀ n, x n = sectionD A V (n - 1) n (x' (n - 1))) ∧
        ∀ n, y n = (φ.f n).hom.app (op V) (x' n) + sectionD B V (n - 1) n (y' (n - 1)) := by
  have hx' (m : ℤ) : x m ∈ closedSections A V m := by
    have h := hx (m + 1)
    rw [add_sub_cancel_right] at h
    exact h
  have h1 (m : ℤ) : ∃ c, x (m + 1) = sectionD A V m (m + 1) c := by
    have h := exists_eq_sectionD_of_app a b hA hB φ (hx' (m + 1)) ⟨_, hxy (m + 1)⟩
    rw [add_sub_cancel_right] at h
    exact h
  choose c hc using h1
  have h2 (m : ℤ) : ∃ e ∈ closedSections A V m, ∃ f,
      y m = (φ.f m).hom.app (op V) (c m + e) + sectionD B V (m - 1) m f := by
    have h3 : y m - (φ.f m).hom.app (op V) (c m) ∈ closedSections B V m := by
      have h := hxy (m + 1)
      rw [add_sub_cancel_right] at h
      refine (map_sub (sectionD B V m (m + 1)) _ _).trans (sub_eq_zero.2 ?_)
      rw [← h, hc, app_sectionD]
    obtain ⟨e, he, f, h⟩ := exists_eq_app_add_sectionD a b hA hB φ h3
    exact ⟨e, he, f, by rw [map_add, add_assoc, ← h, add_sub_cancel]⟩
  choose e he h4 using h2
  have h5 (m : ℤ) : ∃ f, y (m + 1) = (φ.f (m + 1)).hom.app (op V) (c (m + 1) + e (m + 1)) +
      sectionD B V m (m + 1) f := by
    have h := h4 (m + 1)
    rw [add_sub_cancel_right] at h
    exact h
  choose f hf using h5
  refine ⟨fun n => c n + e n, f, fun n => ?_, fun n => ?_⟩
  · have h := hc (n - 1)
    have h' : sectionD A V (n - 1) (n - 1 + 1) (e (n - 1)) = 0 := he (n - 1)
    rw [← add_zero (sectionD A V _ _ _), ← h', ← map_add, sub_add_cancel] at h
    exact h
  · have h := hf (n - 1)
    rw [sub_add_cancel] at h
    exact h

end sections

/-! ### The classes of a sheaf -/

section lift

open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {𝒩 : Nerve ι} {k : Type u} [CommRing k]
  {X : TopCat.{u}} (O : 𝒩.S → Opens X) (hO : ∀ i j, i ≤ j → O j ≤ O i)
  [HasDerivedCategory.{w} (ModuleSheaf k X)]

/-- **Lifting of the classes of a sheaf.** Let `κ` be a morphism from a sheaf `S` in degree `q` to
the complex `K`, such that on the sets `O i` the sections of `S` are the classes of degree `q` of
`K`. Let `ξ` be closed sections of degree `q` on the sets with `p + 1` vertices, whose differential
`δ ξ` is exact. Then `ξ` is, up to exact sections, the leading part of a cocycle of the complex of
all cochains with values in `K`. -/
theorem exists_cocycle {K : CochainComplex (ModuleSheaf k X) ℤ} (a : ℤ) [K.IsStrictlyGE a]
    (hK : ∀ i p, IsExtAcyclic.{u} ((free k X).obj (O i)) (K.X p)) {S : ModuleSheaf k X} {q : ℤ}
    (κ : (singleFunctor (ModuleSheaf k X) 0).obj S ⟶ (Q.obj K)⟦q⟧)
    (hκ : ∀ i, Function.Bijective fun φ : (free k X).obj (O i) ⟶ S =>
      (singleFunctor (ModuleSheaf k X) 0).map φ ≫ κ) {p : ℕ}
    (ξ : ∀ i, closedSections K (O i) q) (hξ : ∀ i, i.1.card ≠ p + 1 → ξ i = 0)
    (hδ : ∀ j, ∃ c, ∑ i, eps i.1 j.1 •
      (if h : i < j then (K.X q).res (hO i j h.le) (ξ i).1 else 0) = sectionD K (O j) (q - 1) q c) :
    ∃ w : ∀ i, ∀ n : ℤ, (K.X n).obj.obj (op (O i)), (secDiagram O hO K).D w = 0 ∧
      (∀ i, ∀ n : ℤ, (i.1.card : ℤ) + n ≠ p + 1 + q → w i n = 0) ∧
      (∀ i, i.1.card < p + 1 → w i = 0) ∧
      ∀ i, i.1.card = p + 1 → ∃ c, w i q = (ξ i).1 + sectionD K (O i) (q - 1) q c := by
  classical
  obtain ⟨J, j, _, _, hJ, _⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_mono_quasiIso_injective K (a - 1) a
  have hJ' (i : 𝒩.S) (p : ℤ) : IsExtAcyclic.{u} ((free k X).obj (O i)) (J.X p) := .of_injective _ _
  obtain ⟨f, hf, hfκ⟩ := exists_homClass_eq (P := S) (n := q) (a - 1)
    (fun p => IsExtAcyclic.of_injective.{u} S (J.X p)) (κ ≫ (Q.map j)⟦q⟧')
  choose s hs using fun i => (hκ i).surjective (sectionClass (O i) q (ξ i))
  -- the sections `s i` of `S` are compatible
  have hs0 (i : 𝒩.S) (hi : i.1.card ≠ p + 1) : s i = 0 := (hκ i).injective ((hs i).trans (by
    simp [hξ i hi]))
  have hsδ (l : 𝒩.S) : ∑ i, eps i.1 l.1 • (if h : i < l then
      (free k X).map (homOfLE (hO i l h.le)) ≫ s i else 0) = 0 := by
    obtain ⟨c, hc⟩ := hδ l
    let ζ (i : 𝒩.S) : closedSections K (O l) q := if h : i < l then
      ⟨(K.X q).res (hO i l h.le) (ξ i).1, res_mem_closedSections _ (ξ i).2⟩ else 0
    have h1 : sectionClass (O l) q (∑ i, eps i.1 l.1 • ζ i) = 0 := by
      refine sectionClass_eq_zero c (hc.symm.trans ?_)
      rw [AddSubmonoidClass.coe_finsetSum]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i < l <;> simp [ζ, h]
    refine (hκ l).injective (Eq.trans ?_ (h1.trans ?_))
    · simp only [Functor.map_sum, Preadditive.sum_comp, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Functor.map_zsmul, Preadditive.zsmul_comp, map_zsmul]
      refine congrArg _ ?_
      by_cases h : i < l
      · simp only [ζ, h, dite_true]
        rw [sectionClass_res (hO i l h.le) (ξ i), Functor.map_comp, Category.assoc, ← hs]
      · simp [ζ, h]
    · simp
  let y (i : 𝒩.S) : closedSections J (O i) q := ⟨freeHomEquiv (s i ≫ f), by
    refine (freeHomEquiv_comp (s i ≫ f) (J.d q (q + 1))).symm.trans ?_
    rw [Category.assoc, hf, Limits.comp_zero, map_zero]⟩
  have hy (i : 𝒩.S) : ∃ c, (y i).1 = (j.f q).hom.app (op (O i)) (ξ i).1 +
      sectionD J (O i) (q - 1) q c := by
    have h1 : sectionClass (O i) q (y i - ⟨_, app_mem_closedSections j (ξ i).2⟩) = 0 := by
      rw [map_sub, sectionClass_app, ← hs, sub_eq_zero, Category.assoc, ← hfκ, ← homClass_precomp,
        sectionClass_apply]
      congr 1
      exact freeHomEquiv.symm_apply_apply _
    obtain ⟨c, hc⟩ := (sectionClass_eq_zero_iff (a - 1) (hJ' i)).1 h1
    exact ⟨c, (sub_eq_iff_eq_add'.1 hc.symm)⟩
  let z (i : 𝒩.S) : ∀ n : ℤ, (J.X n).obj.obj (op (O i)) := Pi.single q (y i).1
  have hz : (secDiagram O hO J).D z = 0 := by
    refine funext fun l => funext fun n => (secDiagram_D O hO z l n).trans ?_
    rw [sectionD_single (y l) (by omega), smul_zero, zero_add]
    by_cases hn : n = q
    · subst hn
      refine Eq.trans ?_ ((congrArg (fun φ => freeHomEquiv (φ ≫ f)) (hsδ l)).trans (by simp))
      rw [Preadditive.sum_comp, map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Preadditive.zsmul_comp, map_zsmul]
      refine congrArg _ ?_
      by_cases h : i < l
      · simp only [h, dite_true, z, Pi.single_eq_same]
        rw [Category.assoc]
        exact (freeHomEquiv_map_comp (homOfLE (hO i l h.le)) (s i ≫ f)).symm
      · simp [h]
    · refine sum_eq_zero fun i _ => ?_
      simp [z, Pi.single_eq_of_ne hn]
  have hz0 (i : 𝒩.S) (hi : i.1.card < p + 1) : z i = 0 := by
    have : (y i).1 = 0 := by simp [y, hs0 i hi.ne]
    simp only [z, this, Pi.single_zero]
  obtain ⟨w, v, hw, hwz, hw0, hv0⟩ := exists_cycle_lift (secDiagram O hO K) (secDiagram O hO J)
    (fun i => secMap j (O i)) (fun i a => funext fun n => app_sectionD j _ _ _ _)
    (fun i l h a => funext fun n => app_res _ _ _)
    (fun i x y hx hxy => by
      obtain ⟨x', y', h1, h2⟩ := secMap_exact j a (a - 1) (hK i) (hJ' i) x y (congrFun hx)
        (congrFun hxy)
      exact ⟨x', y', funext h1, funext h2⟩) (p + 1) z hz hz0
  refine ⟨_, secDiagram_D_part O hO hw (p + 1 + q), fun i n h => ite_eq_right h, fun i hi =>
    funext fun n => ?_, fun i hi => ?_⟩
  · simp [hw0 i hi]
  · have h1 : w i q ∈ closedSections K (O i) q := by
      have h2 := congrFun hw i
      rw [Diagram.D_apply, sum_eps_eq_zero _ hw0 hi.le, add_zero] at h2
      have h3 := congrArg (((-1 : ℤ) ^ 𝒩.idx.rk i) • ·) h2
      simp only [neg_one_smul_smul] at h3
      have h4 : sectionD K (O i) (q + 1 - 1) (q + 1) (w i (q + 1 - 1)) = 0 :=
        congrFun (h3.trans (smul_zero _)) (q + 1)
      rwa [add_sub_cancel_right] at h4
    obtain ⟨c, hc⟩ := hy i
    have h2 : (y i).1 = (j.f q).hom.app (op (O i)) (w i q) + sectionD J (O i) (q - 1) q
        (((-1 : ℤ) ^ 𝒩.idx.rk i) • v i (q - 1)) := by
      have h2 := congrFun hwz i
      rw [Pi.add_apply, Diagram.D_apply, sum_eps_eq_zero _ hv0 hi.le, add_zero] at h2
      rw [map_zsmul]
      exact (Pi.single_eq_same (M := fun n : ℤ => (J.X n).obj.obj (op (O i))) q (y i).1).symm.trans
        (congrFun h2 q)
    obtain ⟨e, he⟩ := exists_eq_sectionD_of_app a (a - 1) (hK i) (hJ' i) j
      (sub_mem h1 (ξ i).2) ⟨c - ((-1 : ℤ) ^ 𝒩.idx.rk i) • v i (q - 1), by
        rw [map_sub, map_sub, sub_eq_sub_iff_add_eq_add, ← h2, hc, add_comm]⟩
    refine ⟨e, (ite_eq_left (by omega)).trans ?_⟩
    rw [← he, add_sub_cancel]

end lift

/-! ### The summand of degree `q` as a sheaf -/

section decomposition

/-- An adjunction with an invertible unit transports a bijectivity statement to the image of the
left adjoint. -/
theorem bijective_comp_homEquiv_symm {A B : Type*} [Category* A] [Category* B] {L : A ⥤ B}
    {R : B ⥤ A} (adj : L ⊣ R) [IsIso adj.unit] {P T : A} {G : B} (κ : T ⟶ R.obj G)
    (h : Function.Bijective fun φ : P ⟶ T => φ ≫ κ) :
    Function.Bijective fun φ : L.obj P ⟶ L.obj T => φ ≫ (adj.homEquiv T G).symm κ := by
  let e : (P ⟶ T) ≃ (P ⟶ R.obj (L.obj T)) := (asIso (adj.unit.app T)).homToEquiv
  refine (Function.Bijective.of_comp_iff' (adj.homEquiv P G).bijective _).1 ?_
  refine (Function.Bijective.of_comp_iff _
    ((adj.homEquiv P _).symm.bijective.comp e.bijective)).1 ?_
  convert h using 1
  funext φ
  simp [e, Adjunction.homEquiv_unit, Adjunction.homEquiv_counit]

variable {k : Type u} [CommRing k] {Y : TopCat.{u}} [HasDerivedCategory.{w} (ModuleSheaf k Y)]

/-- If `P` has no morphisms of degree `q` to the other summands of a decomposition, then its
morphisms of degree `q` are those to the summand in degree `q`. -/
theorem bijective_comp_shift_ι {C : Type*} [Category* C] [Preadditive C] [Limits.HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {t : TStructure C}
    {X P : C} (D : t.DegreeDecomposition X) (q : ℤ)
    (h : ∀ n, n ≠ q → ∀ f : P ⟶ (D.obj n)⟦q⟧, f = 0) :
    Function.Bijective fun φ : P ⟶ (D.obj q)⟦q⟧ => φ ≫ (D.ι q)⟦q⟧' := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun f => f ≫ (D.π q)⟦q⟧', fun φ => ?_, fun f => ?_⟩
  · simp only [Category.assoc, ← Functor.map_comp, D.ι_π, CategoryTheory.Functor.map_id,
      Category.comp_id]
  · have h1 : f = ∑ n ∈ D.support, (f ≫ (D.π n)⟦q⟧') ≫ (D.ι n)⟦q⟧' := by
      simp only [Category.assoc, ← Functor.map_comp, ← Preadditive.comp_sum, ← Functor.map_sum,
        D.sum_π_ι, CategoryTheory.Functor.map_id, Category.comp_id]
    refine Eq.trans ?_ h1.symm
    symm
    refine Finset.sum_eq_single q (fun n _ hn => ?_) fun hq => ?_
    · rw [h n hn (f ≫ (D.π n)⟦q⟧'), Limits.zero_comp]
    · rw [D.π_eq_zero hq, Functor.map_zero, Limits.comp_zero, Limits.zero_comp]

/-- `j_! j⁻¹ P_V = P_V` for `V ≤ W`, in the derived category; `j` is the inclusion of `W`. -/
theorem nonempty_extendZero_free (W : Opens Y)
    [HasDerivedCategory.{w'} (ModuleSheaf k (TopCat.of W))] {V : Opens Y} (hV : V ≤ W) :
    Nonempty ((extendZero k (isOpenEmbedding_openIncl W)).mapDerivedCategory.obj
      ((singleFunctor _ 0).obj ((free k _).obj ((Opens.map (openIncl W)).obj V))) ≅
        (singleFunctor (ModuleSheaf k Y) 0).obj ((free k Y).obj V)) := by
  let hj := isOpenEmbedding_openIncl W
  have := isIso_extendZeroAdj_counit_app hj (C := (free k Y).obj V) (by
    rw [range_openIncl]
    exact fun x hx => supportedOn_free V x fun h => hx (hV h))
  exact ⟨((extendZero k hj).mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (singleFunctor (ModuleSheaf k Y) 0).mapIso ((extendZero k hj).mapIso
      ((freePullbackIso k (openIncl W)).app V).symm ≪≫
        asIso ((extendZeroAdj k hj).counit.app ((free k Y).obj V)))⟩

/-- **The summand of degree `q` as a sheaf on `Y`.** The restriction of the complex `K` to `W` is a
direct sum of objects in one degree. Then there is a sheaf `S` on `Y`, the summand of degree `q`
extended by zero, with a morphism to `K` of degree `q`, such that the classes of degree `q` of `K`
on the sets `O i ≤ W` are the sections of `S`. -/
theorem exists_sheaf_of_decomposition (K : CochainComplex (ModuleSheaf k Y) ℤ) (W : Opens Y)
    [HasDerivedCategory.{w'} (ModuleSheaf k (TopCat.of W))]
    (D : TStructure.DegreeDecomposition TStructure.t
      ((pullback k (openIncl W)).mapDerivedCategory.obj (Q.obj K)))
    {ι : Type*} (O : ι → Opens Y) (hOW : ∀ i, O i ≤ W)
    (acyclic : ∀ (i : ι) (q m : ℤ), q ≠ m → ∀ f : (singleFunctor _ 0).obj
      ((free k _).obj ((Opens.map (openIncl W)).obj (O i))) ⟶ (D.obj q)⟦m⟧, f = 0) (q : ℤ) :
    ∃ (S : ModuleSheaf k Y) (κ : (singleFunctor (ModuleSheaf k Y) 0).obj S ⟶ (Q.obj K)⟦q⟧),
      ∀ i, Function.Bijective fun φ : (free k Y).obj (O i) ⟶ S =>
        (singleFunctor (ModuleSheaf k Y) 0).map φ ≫ κ := by
  have := D.isLE q
  have := D.isGE q
  obtain ⟨S, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE (D.obj q) q
  let hj := isOpenEmbedding_openIncl W
  let R := (pullback k (openIncl W)).mapDerivedCategory
  let L := (extendZero k hj).mapDerivedCategory
  let adj : L ⊣ R := (extendZeroAdj k hj).mapDerivedCategory
  have := isIso_extendZeroAdj_unit (k := k) hj
  have : IsIso adj.unit := isIso_unit_mapDerivedCategory _
  -- the summand of degree `q`, shifted to the degree `0`
  let e' : (singleFunctor _ 0).obj S ≅ (D.obj q)⟦q⟧ :=
    ((singleFunctors (ModuleSheaf k (TopCat.of W))).shiftIso q 0 q (add_zero q)).symm.app S ≪≫
      (shiftFunctor _ q).mapIso e.symm
  let κ : (singleFunctor _ 0).obj S ⟶ R.obj ((Q.obj K)⟦q⟧) :=
    (e'.hom ≫ (D.ι q)⟦q⟧') ≫ (R.commShiftIso q).inv.app (Q.obj K)
  have hκ (i : ι) : Function.Bijective fun φ : (singleFunctor _ 0).obj ((free k _).obj
      ((Opens.map (openIncl W)).obj (O i))) ⟶ (singleFunctor _ 0).obj S => φ ≫ κ := by
    have h1 := bijective_comp_shift_ι D q fun n hn => acyclic i n q hn
    have h2 := (((R.commShiftIso q).symm.app (Q.obj K)).homToEquiv.bijective.comp h1).comp
      (e'.homToEquiv (Z := (singleFunctor _ 0).obj ((free k _).obj
        ((Opens.map (openIncl W)).obj (O i))))).bijective
    refine (congrArg Function.Bijective (funext fun φ => ?_)).mp h2
    simp [κ]
  have h1 (i : ι) := bijective_comp_homEquiv_symm adj κ (hκ i)
  let σ := (extendZero k hj).mapDerivedCategorySingleFunctor 0
  refine ⟨(extendZero k hj).obj S, σ.inv.app S ≫ (adj.homEquiv _ _).symm κ, fun i => ?_⟩
  obtain ⟨α⟩ := nonempty_extendZero_free (k := k) W (hOW i)
  have h2 := (α.homFromEquiv.bijective.comp (h1 i)).comp ((α.symm.homFromEquiv.bijective.comp
    (σ.symm.app S).homToEquiv.bijective).comp
      (⟨Functor.map_injective _, Functor.map_surjective _⟩ : Function.Bijective
        ((singleFunctor (ModuleSheaf k Y) 0).map (X := (free k Y).obj (O i))
          (Y := (extendZero k hj).obj S))))
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp h2
  simp

open Limits in
open scoped ZeroObject in
/-- An object in degree 0 is its own decomposition. -/
noncomputable def degreeZero {C : Type*} [Category* C] [Preadditive C] [Limits.HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)
    (X : C) [t.IsLE X 0] [t.IsGE X 0] : t.DegreeDecomposition X where
  obj n := if n = 0 then X else 0
  ι n := if h : n = 0 then eqToHom (ite_eq_left h) else 0
  π n := if h : n = 0 then eqToHom (ite_eq_left h).symm else 0
  support := {0}
  isLE n := by
    by_cases h : n = 0
    · subst h; simpa
    · rw [ite_eq_right h]; infer_instance
  isGE n := by
    by_cases h : n = 0
    · subst h; simpa
    · rw [ite_eq_right h]; infer_instance
  ι_π n := by
    by_cases h : n = 0
    · subst h; simp
    · exact Limits.IsZero.eq_of_src (by rw [ite_eq_right h]; exact Limits.isZero_zero C) _ _
  ι_π_of_ne {n m} h := by
    by_cases h1 : n = 0
    · rw [dite_eq_right (fun h2 : m = 0 => h (h1.trans h2.symm)), Limits.comp_zero]
    · rw [dite_eq_right h1, Limits.zero_comp]
  sum_π_ι := by simp

theorem isZero_degreeZero_obj {C : Type*} [Category* C] [Preadditive C] [Limits.HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)
    (X : C) [t.IsLE X 0] [t.IsGE X 0] {n : ℤ} (hn : n ≠ 0) :
    Limits.IsZero ((degreeZero t X).obj n) := by
  rw [show (degreeZero t X).obj n = _ from ite_eq_right hn]
  exact Limits.isZero_zero C

end decomposition

/-! ### The smooth forms -/

section forms

open Set Module Bundle Collation
open scoped Manifold

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {ι : Type*} [Fintype ι] [LinearOrder ι] {𝒩 : Nerve ι}

/-- The smooth forms on `U` as sections of the complex of sheaves. -/
noncomputable def toSection (U : Opens M) (n : ℕ) : smoothForms I ℂ ℂ U n →ₗ[ℂ]
    ((DeRhamSheaf.complex I M ℂ ℂ).X n).obj.obj (op U) where
  toFun ω := DeRhamSheaf.complexMk ℂ ω.2.1
  map_add' ω η := map_add ((DeRhamSheaf.complexXIso I M ℂ ℂ n).inv.hom.app (op U)).hom
    (DeRhamSheaf.mk ℂ ω.2.1) (DeRhamSheaf.mk ℂ η.2.1)
  map_smul' c ω := map_smul ((DeRhamSheaf.complexXIso I M ℂ ℂ n).inv.hom.app (op U)).hom
    c (DeRhamSheaf.mk ℂ ω.2.1)

theorem toSection_injective (U : Opens M) (n : ℕ) :
    Function.Injective (toSection (I := I) U n) := fun _ _ h =>
  smoothForms.ext' (DeRhamSheaf.complexMk_eq_complexMk_iff.1 h)

theorem toSection_surjective (U : Opens M) (n : ℕ) :
    Function.Surjective (toSection (I := I) U n) := fun s => by
  obtain ⟨ω, hω, rfl⟩ := DeRhamSheaf.exists_complexMk_eq s
  exact ⟨⟨_, cut_mem hω⟩, DeRhamSheaf.complexMk_eq_complexMk_iff.2 fun _ hx => cut_of_mem hx⟩

/-- The two complexes of all cochains, with smooth forms and with sections, have the same
differential. -/
theorem toSection_D (U : 𝒩.S → Opens (TopCat.of M)) (hU : ∀ i j, i ≤ j → U j ≤ U i)
    (w : ∀ i, ∀ n : Fin (finrank ℝ E + 1), smoothForms I ℂ ℂ (U i) n)
    (w' : ∀ i, ∀ n : ℤ, ((DeRhamSheaf.complex I M ℂ ℂ).X n).obj.obj (op (U i)))
    (hw : ∀ i (n : Fin (finrank ℝ E + 1)), toSection (U i) n (w i n) = w' i (n : ℕ)) (j : 𝒩.S)
    (n : Fin (finrank ℝ E + 1)) :
    toSection (U j) n ((deRhamDiagram I ℂ ℂ U fun i j hij => hU i j hij.le).D w j n) =
      (secDiagram U hU (DeRhamSheaf.complex I M ℂ ℂ)).D w' j (n : ℕ) := by
  rw [Diagram.D_apply, secDiagram_D, Pi.add_apply, map_add, Finset.sum_apply, map_sum]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · rw [Pi.smul_apply, map_zsmul]
    refine congrArg _ ?_
    induction n using Fin.cases with
    | zero =>
      rw [show w' j _ = 0 from section_eq_of_isZero
        (DeRhamSheaf.isZero_complex_of_neg (by simp)) _ _, map_zero]
      exact map_zero (toSection (U j) 0)
    | succ k =>
      have h : ((k.succ : ℕ) : ℤ) - 1 = (k.castSucc : ℕ) := by simp
      rw [h, ← hw j k.castSucc]
      refine Eq.trans ?_ (DeRhamSheaf.sectionD_complexMk (w j k.castSucc).2.1).symm
      exact DeRhamSheaf.complexMk_eq_complexMk_iff.2 fun x hx => cut_of_mem hx
  · rw [Pi.smul_apply, map_zsmul]
    refine congrArg _ ?_
    by_cases h : i < j
    · rw [Diagram.rr_of_lt _ h, dite_eq_left h, ← hw]
      refine Eq.trans ?_ (DeRhamSheaf.res_complexMk (hU i j h.le) (w i n).2.1).symm
      exact DeRhamSheaf.complexMk_eq_complexMk_iff.2 fun x hx => cut_of_mem hx
    · rw [Diagram.rr, dite_eq_right h, dite_eq_right h]
      exact map_zero _

private theorem neg_eq_sub_of_eq_add {A : Type*} [AddCommGroup A] {a b c : A} (h : a = b + c) :
    -c = b - a := by
  rw [h, sub_add_cancel_left]

/-- `LerayDegenerates` for the sets `h⁻¹(O i)`, if in every degree the classes of the direct image
on the sets `O i` are the sections of a sheaf. -/
theorem lerayDegenerates_of_sheaves {Y : TopCat.{0}} [HasDerivedCategory.{w} (ModuleSheaf ℂ Y)]
    (h : TopCat.of M ⟶ Y) (O : 𝒩.S → Opens Y)
    (hO : ∀ i j, i ≤ j → O j ≤ O i)
    (H : ∀ q : ℕ, ∃ (S : ModuleSheaf ℂ Y) (κ : (singleFunctor (ModuleSheaf ℂ Y) 0).obj S ⟶
      (Q.obj (pushforwardComplex h (DeRhamSheaf.complex I M ℂ ℂ)))⟦(q : ℤ)⟧),
        ∀ i, Function.Bijective fun φ : (free ℂ Y).obj (O i) ⟶ S =>
          (singleFunctor (ModuleSheaf ℂ Y) 0).map φ ≫ κ) :
    LerayDegenerates (I := I) (fun i => (Opens.map h).obj (O i))
      fun i j hij => (Opens.map h).monotone (hO i j hij) := by
  classical
  intro p q x hx hxc
  let U (i : 𝒩.S) : Opens (TopCat.of M) := (Opens.map h).obj (O i)
  have hU (i j : 𝒩.S) (hij : i ≤ j) : U j ≤ U i := (Opens.map h).monotone (hO i j hij)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have : SigmaCompactSpace M := inferInstance
  obtain ⟨S, κ, hκ⟩ := H q
  have h1 (i : 𝒩.S) : ∃ ω, DeRhamCohomologyOn.mk ω = x i ∧ (i.1.card ≠ p + 1 → ω = 0) := by
    by_cases hi : i.1.card = p + 1
    · obtain ⟨ω, hω⟩ := DeRhamCohomologyOn.mk_surjective (x i)
      exact ⟨ω, hω, fun h => (h hi).elim⟩
    · exact ⟨0, (map_zero _).trans (hx i hi).symm, fun _ => rfl⟩
  choose ω hω hω0 using h1
  have hδ (j : 𝒩.S) : ∃ c, ∑ i, eps i.1 j.1 • (if h' : i < j then
      ((DeRhamSheaf.complex I M ℂ ℂ).X q).res (hU i j h'.le)
        (DeRhamSheaf.closedSection (U i) q (ω i)).1 else 0) =
      sectionD (DeRhamSheaf.complex I M ℂ ℂ) (U j) ((q : ℕ) - 1) (q : ℕ) c := by
    let θ (i : 𝒩.S) : closedForms I ℂ q ℂ (U j).isOpen := if h' : i ≤ j then
      ⟨(ω i).1, closedForms_mono (U j).isOpen (hU i j h') (ω i).2⟩ else 0
    have h2 : DeRhamCohomologyOn.mk (∑ i, eps i.1 j.1 • θ i) = 0 := by
      refine Eq.trans ?_ (congrFun hxc j)
      rw [map_sum, cechD]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul]
      refine congrArg _ ?_
      by_cases h' : i ≤ j
      · simp only [θ, h', dite_true, ← hω]
        rfl
      · simp [θ, h']
    obtain ⟨c, hc⟩ := DeRhamSheaf.exists_sectionD_eq_closedSection_iff.2
      (DeRhamCohomologyOn.mk_eq_zero_iff.1 h2)
    refine ⟨c, Eq.trans ?_ hc.symm⟩
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h2 : eps i.1 j.1 = 0
    · simp [h2]
    · have h' : i < j := eps_lt h2
      rw [map_zsmul, dite_eq_left h', show θ i = _ from dite_eq_left h'.le]
      exact congrArg (eps i.1 j.1 • ·) (DeRhamSheaf.res_complexMk (hU i j h'.le) (ω i).2.1)
  obtain ⟨w', hw', hwd, hwc, hwl⟩ := exists_cocycle (p := p) O hO (K := pushforwardComplex h
    (DeRhamSheaf.complex I M ℂ ℂ)) 0 (fun i n =>
      ((DeRhamSheaf.cocyclesSplit_complex n).pushforward h).isExtAcyclic_free (O i)) κ hκ
    (fun i => DeRhamSheaf.closedSection (U i) q (ω i)) (fun i hi => by
      rw [hω0 i hi]; exact map_zero _) hδ
  choose w hw using fun i (n : Fin (finrank ℝ E + 1)) =>
    toSection_surjective (I := I) (U i) n (w' i (n : ℕ))
  refine ⟨w, ?_, fun i n hn => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · refine funext fun j => funext fun n => toSection_injective _ _ ?_
    refine (toSection_D U hU w w' hw j n).trans ?_
    exact (congrFun (congrFun hw' j) _).trans (map_zero _).symm
  · refine toSection_injective _ _ ((hw i n).trans ((hwd i _ ?_).trans (map_zero _).symm))
    exact_mod_cast hn
  · refine funext fun n => toSection_injective _ _ ((hw i n).trans ?_)
    rw [hwc i hi]
    exact (map_zero _).symm
  · obtain ⟨c, hc⟩ := hwl i hi
    have h2 : toSection (I := I) (U i) q (w i q) = (DeRhamSheaf.closedSection (U i) q (ω i)).1 +
      sectionD (DeRhamSheaf.complex I M ℂ ℂ) (U i) ((q : ℕ) - 1) (q : ℕ) c := (hw i q).trans hc
    have h3 : toSection (I := I) (U i) q (w i q) ∈
        closedSections (DeRhamSheaf.complex I M ℂ ℂ) (U i) (q : ℕ) := by
      rw [h2]
      exact add_mem (DeRhamSheaf.closedSection (U i) q (ω i)).2
        (sectionD_mem_closedSections _ _ _ c)
    have h4 := (DeRhamSheaf.complexMk_mem_closedSections_iff (𝕜 := ℂ) (h := (w i q).2.1)).1 h3
    refine ⟨h4, (hω i).symm.trans (DeRhamCohomologyOn.mk_eq_mk_iff.2 ?_)⟩
    refine (DeRhamSheaf.exists_sectionD_eq_closedSection_iff (ω := ω i - ⟨_, h4⟩)).1 ⟨-c, ?_⟩
    refine (map_neg (sectionD (DeRhamSheaf.complex I M ℂ ℂ) (U i) ((q : ℕ) - 1) (q : ℕ)) c).trans
      (Eq.trans ?_ (congrArg Subtype.val
        (map_sub (DeRhamSheaf.closedSection (U i) q) (ω i) ⟨_, h4⟩)).symm)
    exact neg_eq_sub_of_eq_add h2

/-- **(S1) from a decomposition of the direct image.** `D` is a decomposition of the restriction to
the open set `W` (in the paper `B ∖ 0`) of `R h_* ℂ = (V ↦ Ω^•(h⁻¹ V))` as a direct sum of objects
in one degree, for the standard t-structure. `acyclic` is the first part of (S2)(a): the summand of
degree `q` is `R^q[-q]`, and `H^{m-q}(O_i, R^q) = 0` for `m ≠ q`. Then the Leray spectral sequence
of the covering `h⁻¹(O_i)` degenerates, in the sense of `LerayDegenerates`. -/
theorem lerayDegenerates_of_decomposition {Y : TopCat.{0}}
    [HasDerivedCategory.{w} (ModuleSheaf ℂ Y)] (h : TopCat.of M ⟶ Y) (W : Opens Y)
    [HasDerivedCategory.{w'} (ModuleSheaf ℂ (TopCat.of W))]
    (D : TStructure.DegreeDecomposition TStructure.t
      ((pullback ℂ (openIncl W)).mapDerivedCategory.obj
        (Q.obj (pushforwardComplex h (DeRhamSheaf.complex I M ℂ ℂ)))))
    (O : 𝒩.S → Opens Y) (hO : ∀ i j, i ≤ j → O j ≤ O i) (hOW : ∀ i, O i ≤ W)
    (acyclic : ∀ (i : 𝒩.S) (q m : ℤ), q ≠ m → ∀ f : (singleFunctor _ 0).obj
      ((free ℂ _).obj ((Opens.map (openIncl W)).obj (O i))) ⟶ (D.obj q)⟦m⟧, f = 0) :
    LerayDegenerates (I := I) (fun i => (Opens.map h).obj (O i))
      fun i j hij => (Opens.map h).monotone (hO i j hij) :=
  lerayDegenerates_of_sheaves h O hO fun q =>
    exists_sheaf_of_decomposition _ W D O hOW acyclic q

/-- The hypothesis `s1` of `Scheme.theorem_3_3` for the sets `h⁻¹(μ_t O_I)`, from a decomposition of
the direct image on `W = B ∖ 0`. Here `O_I` is the intersection of the `O_i`, `i ∈ I`. -/
theorem lerayDegenerates_tube {B : Type} [NormedAddCommGroup B]
    [HasDerivedCategory.{w} (ModuleSheaf ℂ (TopCat.of B))] (h : C(M, B))
    (dil : ℝ → B ≃ₜ B) (O : ι → Opens B) (t : ℝ) (W : Opens (TopCat.of B))
    [HasDerivedCategory.{w'} (ModuleSheaf ℂ (TopCat.of W))]
    (D : TStructure.DegreeDecomposition TStructure.t
      ((pullback ℂ (openIncl W)).mapDerivedCategory.obj
        (Q.obj (pushforwardComplex (TopCat.ofHom h) (DeRhamSheaf.complex I M ℂ ℂ)))))
    (hOW : ∀ i, tube (.id B) dil O t i ≤ W)
    (acyclic : ∀ i (q m : ℤ), q ≠ m → ∀ f : (singleFunctor _ 0).obj
      ((free ℂ _).obj ((Opens.map (openIncl W)).obj (tube (.id B) dil O t i))) ⟶ (D.obj q)⟦m⟧,
        f = 0) :
    LerayDegenerates (I := I) (tube h dil O t) (tube_anti h dil O t) :=
  lerayDegenerates_of_decomposition (TopCat.ofHom h) W D (tube (.id B) dil O t)
    (fun _ _ hij _ hx i hi => hx i (hij hi)) hOW acyclic

/-! ### The example -/

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {ι : Type*} [Fintype ι] [LinearOrder ι] {𝒩 : Nerve ι}

/-- **Example.** The hypotheses of `lerayDegenerates_of_decomposition` for the identity of a
Euclidean space `V`, an open set `W`, for example `V ∖ 0`, and convex open sets `O i` in `W`: the
direct image is the constant sheaf in degree 0, and convex sets have no cohomology in degrees `≠ 0`.
The sets `O i` can cover a spherical shell, whose cohomology is not zero. -/
theorem exists_decomposition_convex [HasDerivedCategory.{w} (ModuleSheaf ℂ (TopCat.of V))]
    (W : Opens (TopCat.of V)) [HasDerivedCategory.{w'} (ModuleSheaf ℂ (TopCat.of W))]
    (O : 𝒩.S → Opens (TopCat.of V)) (hOW : ∀ i, O i ≤ W) (hO : ∀ i, Convex ℝ (O i : Set V)) :
    ∃ D : TStructure.DegreeDecomposition TStructure.t
      ((pullback ℂ (openIncl W)).mapDerivedCategory.obj (Q.obj
        (pushforwardComplex (𝟙 (TopCat.of V)) (DeRhamSheaf.complex 𝓘(ℝ, V) V ℂ ℂ)))),
      ∀ (i : 𝒩.S) (q m : ℤ), q ≠ m → ∀ f : (singleFunctor _ 0).obj
        ((free ℂ _).obj ((Opens.map (openIncl W)).obj (O i))) ⟶ (D.obj q)⟦m⟧, f = 0 := by
  let Ω := DeRhamSheaf.complex 𝓘(ℝ, V) V ℂ ℂ
  let K := pushforwardComplex (𝟙 (TopCat.of V)) Ω
  let e : K ≅ Ω := HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) fun _ _ _ =>
    (Category.id_comp _).trans (Category.comp_id _).symm
  let R := (pullback ℂ (openIncl W)).mapDerivedCategory
  let adj := (extendZeroAdj ℂ (isOpenEmbedding_openIncl W)).mapDerivedCategory
  let e' : R.obj (Q.obj K) ≅ (singleFunctor _ 0).obj _ :=
    R.mapIso (Q.mapIso e ≪≫ (DeRhamSheaf.augmentationIso 𝓘(ℝ, V) V ℂ ℂ).symm) ≪≫
      ((pullback ℂ (openIncl W)).mapDerivedCategorySingleFunctor 0).app _
  have : TStructure.t.IsLE (R.obj (Q.obj K)) 0 := TStructure.t.isLE_of_iso e'.symm 0
  have : TStructure.t.IsGE (R.obj (Q.obj K)) 0 := TStructure.t.isGE_of_iso e'.symm 0
  refine ⟨degreeZero _ _, fun i q m hqm => ?_⟩
  by_cases hq : q = 0
  · subst hq
    intro (f : _ ⟶ (R.obj (Q.obj K))⟦m⟧)
    obtain ⟨α⟩ := nonempty_extendZero_free (k := ℂ) W (hOW i)
    let g := α.inv ≫ (adj.homEquiv _ _).symm (f ≫ (R.commShiftIso m).inv.app (Q.obj K))
    have hg : g = 0 := by
      obtain ⟨s, hs⟩ := sectionClass_surjective (V := O i) (n := m) (A := K) 0 (fun p =>
        ((DeRhamSheaf.cocyclesSplit_complex p).pushforward (𝟙 _)).isExtAcyclic_free (O i)) g
      rw [← hs]
      obtain hm | ⟨n, rfl⟩ : m < 0 ∨ ∃ n : ℕ, m = (n + 1 : ℕ) := by
        by_cases hm : m < 0
        · exact .inl hm
        · exact .inr ⟨(m - 1).toNat, by omega⟩
      · rw [show s = 0 from Subtype.ext (section_eq_of_isZero
          (DeRhamSheaf.isZero_complex_of_neg (I := 𝓘(ℝ, V)) (M := V) hm) _ _), map_zero]
      · obtain ⟨ω, hω⟩ := DeRhamSheaf.closedSection_surjective (O i) (n + 1) s
        have : Subsingleton (DeRhamCohomologyOn 𝓘(ℝ, V) ℂ (n + 1) ℂ (O i).isOpen) := by
          obtain h | ⟨y, hy⟩ := (O i : Set V).eq_empty_or_nonempty
          · exact DeRhamCohomologyOn.subsingleton_of_starConvex (y₀ := 0) _
              (h ▸ starConvex_empty 0)
          · exact DeRhamCohomologyOn.subsingleton_of_starConvex _ ((hO i).starConvex hy)
        obtain ⟨c, hc⟩ := DeRhamSheaf.exists_sectionD_eq_closedSection_iff.2
          (DeRhamCohomologyOn.mk_eq_zero_iff.1 
            (Subsingleton.elim (DeRhamCohomologyOn.mk ω) 0))
        exact sectionClass_eq_zero c (hc.trans (congrArg Subtype.val hω))
    have h1 := (cancel_epi α.inv).1 (hg.trans Limits.comp_zero.symm)
    have h2 : f ≫ (R.commShiftIso m).inv.app (Q.obj K) = 0 :=
      (adj.homEquiv _ _).symm.injective (h1.trans (by simp [Adjunction.homEquiv_counit]))
    exact (cancel_mono ((R.commShiftIso m).inv.app (Q.obj K))).1 (h2.trans Limits.zero_comp.symm)
  · intro f
    refine Limits.IsZero.eq_of_tgt ?_ _ _
    refine (shiftFunctor _ m).map_isZero ?_
    exact isZero_degreeZero_obj _ _ hq

/-- **Example.** The covering by convex open sets degenerates; for `h = id` this is the comparison
of the cohomology of the covering with de Rham's cohomology. -/
theorem lerayDegenerates_convex (O : 𝒩.S → Opens V) (hO : ∀ i j, i ≤ j → O j ≤ O i)
    (hO' : ∀ i, Convex ℝ (O i : Set V)) :
    LerayDegenerates (I := 𝓘(ℝ, V)) O hO := by
  let := HasDerivedCategory.standard (ModuleSheaf ℂ (TopCat.of V))
  let W : Opens (TopCat.of V) := ⨆ i, O i
  let := HasDerivedCategory.standard (ModuleSheaf ℂ (TopCat.of W))
  obtain ⟨D, hD⟩ := exists_decomposition_convex W O (fun i => le_iSup O i) hO'
  exact lerayDegenerates_of_decomposition (𝟙 _) W D O hO (fun i => le_iSup O i) hD

end forms

end LeanBridge.SchemeSheaf
