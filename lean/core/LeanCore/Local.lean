/-
Context (true and complete): formal proofs of lemmas in pure mathematics (homological algebra used
for square-integrable harmonic forms on moduli spaces of Higgs bundles).
Nothing here concerns cryptography, code-breaking or security.

Paper: study/note-hausel-all, Section 15.2.
This file: local complexes over a finite simplicial complex, and
**Lemma 15.2 (perturbation)** as it is stated there (`perturb_local`).

Model.  A graded space `𝖳 = ⊕_I 𝖳_I` over the simplices `I` is a finite family `T a`, `a : σ`;
the index `a` stands for a pair (simplex `sx a`, total degree `deg a`).  A linear map `f` between two
such spaces has the components `cmp f b a : T a → T' b`.
`X.Loc n f`: `f` is local and has degree `n`;  `X.Str n f`: moreover it raises the simplex strictly;
`X.Dia n f`: it is diagonal in the simplex, of degree `n`.
-/
import LeanCore.Contraction

set_option linter.unusedSectionVars false

namespace LeanCore

open Finset

variable {𝕜 : Type*} [CommRing 𝕜] {σ ι : Type*} [Fintype σ] [DecidableEq σ]

section Components

variable {T T' T'' : σ → Type*} [∀ a, AddCommGroup (T a)] [∀ a, Module 𝕜 (T a)]
  [∀ a, AddCommGroup (T' a)] [∀ a, Module 𝕜 (T' a)]
  [∀ a, AddCommGroup (T'' a)] [∀ a, Module 𝕜 (T'' a)]

/-- the component `f_{ba} : T_a → T'_b` -/
def cmp (f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)) (b a : σ) : T a →ₗ[𝕜] T' b :=
  LinearMap.proj b ∘ₗ f ∘ₗ LinearMap.single 𝕜 T a

theorem cmp_apply (f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)) (b a : σ) (x : T a) :
    cmp f b a x = f (Pi.single a x) b := rfl

theorem apply_eq_sum (f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)) (z : ∀ a, T a) (b : σ) :
    f z b = ∑ a, cmp f b a (z a) := by
  conv_lhs => rw [← Finset.univ_sum_single z, map_sum, Finset.sum_apply]
  rfl

theorem ext_cmp {f g : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)} (h : ∀ b a, cmp f b a = cmp g b a) : f = g := by
  refine LinearMap.ext fun z => funext fun b => ?_
  rw [apply_eq_sum, apply_eq_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [h]

theorem cmp_comp (g : (∀ a, T' a) →ₗ[𝕜] (∀ a, T'' a)) (f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)) (c a : σ) :
    cmp (g ∘ₗ f) c a = ∑ b, cmp g c b ∘ₗ cmp f b a := by
  ext x
  rw [cmp_apply, LinearMap.comp_apply, apply_eq_sum]
  simp [cmp_apply, LinearMap.sum_apply]

@[simp] theorem cmp_add (f g : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)) (b a : σ) :
    cmp (f + g) b a = cmp f b a + cmp g b a := by ext; simp [cmp_apply]
@[simp] theorem cmp_sub (f g : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)) (b a : σ) :
    cmp (f - g) b a = cmp f b a - cmp g b a := by ext; simp [cmp_apply]
@[simp] theorem cmp_neg (f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)) (b a : σ) :
    cmp (-f) b a = -cmp f b a := by ext; simp [cmp_apply]
@[simp] theorem cmp_zero (b a : σ) : cmp (0 : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)) b a = 0 := by
  ext; simp [cmp_apply]
theorem cmp_sum {κ : Type*} (s : Finset κ) (f : κ → (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)) (b a : σ) :
    cmp (∑ i ∈ s, f i) b a = ∑ i ∈ s, cmp (f i) b a := by
  ext; simp [cmp_apply, LinearMap.sum_apply, Finset.sum_apply]
theorem cmp_one_self (a : σ) : cmp (1 : Module.End 𝕜 (∀ a, T a)) a a = LinearMap.id := by
  ext; simp [cmp_apply]
theorem cmp_one_ne {a b : σ} (h : b ≠ a) : cmp (1 : Module.End 𝕜 (∀ a, T a)) b a = 0 := by
  ext x; simp [cmp_apply, Pi.single_eq_of_ne h]

open Classical in
/-- the part of `f` whose components satisfy `r` -/
noncomputable def part (r : σ → σ → Prop) (f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)) :
    (∀ a, T a) →ₗ[𝕜] (∀ a, T' a) :=
  LinearMap.pi fun b => ∑ a, if r a b then cmp f b a ∘ₗ LinearMap.proj a else 0

open Classical in
theorem cmp_part (r : σ → σ → Prop) (f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)) (b a : σ) :
    cmp (part r f) b a = if r a b then cmp f b a else 0 := by
  ext x
  rw [cmp_apply]
  simp only [part, LinearMap.pi_apply, LinearMap.sum_apply]
  rw [Finset.sum_eq_single a]
  · split_ifs <;> simp
  · intro c _ hc
    split_ifs
    · simp [Pi.single_eq_of_ne hc]
    · simp
  · simp

theorem cmp_part_of {r : σ → σ → Prop} {f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)} {b a : σ} (h : r a b) :
    cmp (part r f) b a = cmp f b a := by classical rw [cmp_part, ite_eq_left h]
theorem cmp_part_not {r : σ → σ → Prop} {f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)} {b a : σ} (h : ¬ r a b) :
    cmp (part r f) b a = 0 := by classical rw [cmp_part, ite_eq_right h]

end Components

/-- The index set of a graded family over the simplices of a finite simplicial complex: `sx a` is the
simplex, `rk I = p(I) = |I| - 1`, `deg a` the total degree, with values in a ring `G`: `G = ℤ` for
graded spaces, and `G = PUnit` (no condition) if all degrees are taken together. -/
structure Idx (σ ι G : Type*) [PartialOrder ι] where
  sx : σ → ι
  rk : ι → ℕ
  rk_mono : StrictMono rk
  deg : σ → G

namespace Idx

variable [PartialOrder ι] {G : Type*} [CommRing G] (X : Idx σ ι G)
variable {T T' T'' : σ → Type*} [∀ a, AddCommGroup (T a)] [∀ a, Module 𝕜 (T a)]
  [∀ a, AddCommGroup (T' a)] [∀ a, Module 𝕜 (T' a)]
  [∀ a, AddCommGroup (T'' a)] [∀ a, Module 𝕜 (T'' a)]

/-- local of degree `n`: `f_{JI} ≠ 0` only for `I ⊂ J` -/
def Loc (n : G) (f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)) : Prop :=
  ∀ a b, cmp f b a ≠ 0 → X.sx a ≤ X.sx b ∧ X.deg b = X.deg a + n
/-- strictly local of degree `n`: `f_{JI} ≠ 0` only for `I ⊊ J` -/
def Str (n : G) (f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)) : Prop :=
  ∀ a b, cmp f b a ≠ 0 → X.sx a < X.sx b ∧ X.deg b = X.deg a + n
/-- diagonal of degree `n`: `f_{JI} ≠ 0` only for `I = J` -/
def Dia (n : G) (f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)) : Prop :=
  ∀ a b, cmp f b a ≠ 0 → X.sx a = X.sx b ∧ X.deg b = X.deg a + n

variable {X} {f f' : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)} {g : (∀ a, T' a) →ₗ[𝕜] (∀ a, T'' a)} {m n : G}

theorem Str.loc (h : X.Str n f) : X.Loc n f := fun a b hb => ⟨(h a b hb).1.le, (h a b hb).2⟩
theorem Dia.loc (h : X.Dia n f) : X.Loc n f := fun a b hb => ⟨(h a b hb).1.le, (h a b hb).2⟩

theorem exists_of_comp {c a : σ} (h : cmp (g ∘ₗ f) c a ≠ 0) :
    ∃ b, cmp g c b ≠ 0 ∧ cmp f b a ≠ 0 := by
  rw [cmp_comp] at h
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨b, fun h0 => hb ?_, fun h0 => hb ?_⟩ <;> simp [h0]

theorem Loc.comp (hg : X.Loc m g) (hf : X.Loc n f) : X.Loc (n + m) (g ∘ₗ f) := by
  intro a c h
  obtain ⟨b, h1, h2⟩ := exists_of_comp h
  have p1 := hg b c h1; have p2 := hf a b h2
  exact ⟨by order, by linear_combination p1.2 + p2.2⟩
theorem Str.comp_loc (hg : X.Str m g) (hf : X.Loc n f) : X.Str (n + m) (g ∘ₗ f) := by
  intro a c h
  obtain ⟨b, h1, h2⟩ := exists_of_comp h
  have p1 := hg b c h1; have p2 := hf a b h2
  exact ⟨by order, by linear_combination p1.2 + p2.2⟩
theorem Loc.comp_str (hg : X.Loc m g) (hf : X.Str n f) : X.Str (n + m) (g ∘ₗ f) := by
  intro a c h
  obtain ⟨b, h1, h2⟩ := exists_of_comp h
  have p1 := hg b c h1; have p2 := hf a b h2
  exact ⟨by order, by linear_combination p1.2 + p2.2⟩
theorem Dia.comp (hg : X.Dia m g) (hf : X.Dia n f) : X.Dia (n + m) (g ∘ₗ f) := by
  intro a c h
  obtain ⟨b, h1, h2⟩ := exists_of_comp h
  have p1 := hg b c h1; have p2 := hf a b h2
  exact ⟨p2.1.trans p1.1, by linear_combination p1.2 + p2.2⟩

theorem Loc.comp' {l : G} (hg : X.Loc m g) (hf : X.Loc n f) (e : n + m = l) : X.Loc l (g ∘ₗ f) :=
  e ▸ hg.comp hf
theorem Str.comp_loc' {l : G} (hg : X.Str m g) (hf : X.Loc n f) (e : n + m = l) :
    X.Str l (g ∘ₗ f) := e ▸ hg.comp_loc hf
theorem Loc.comp_str' {l : G} (hg : X.Loc m g) (hf : X.Str n f) (e : n + m = l) :
    X.Str l (g ∘ₗ f) := e ▸ hg.comp_str hf
theorem Dia.comp' {l : G} (hg : X.Dia m g) (hf : X.Dia n f) (e : n + m = l) : X.Dia l (g ∘ₗ f) :=
  e ▸ hg.comp hf

theorem ne_or_ne {c a : σ} (h : cmp (f + f') c a ≠ 0) : cmp f c a ≠ 0 ∨ cmp f' c a ≠ 0 := by
  by_contra h'
  push Not at h'
  exact h (by rw [cmp_add, h'.1, h'.2, add_zero])

theorem Loc.add (h : X.Loc n f) (h' : X.Loc n f') : X.Loc n (f + f') := fun a b hb =>
  (ne_or_ne hb).elim (h a b) (h' a b)
theorem Str.add (h : X.Str n f) (h' : X.Str n f') : X.Str n (f + f') := fun a b hb =>
  (ne_or_ne hb).elim (h a b) (h' a b)
theorem Dia.add (h : X.Dia n f) (h' : X.Dia n f') : X.Dia n (f + f') := fun a b hb =>
  (ne_or_ne hb).elim (h a b) (h' a b)
theorem Loc.neg (h : X.Loc n f) : X.Loc n (-f) := fun a b hb => h a b (by simpa using hb)
theorem Str.neg (h : X.Str n f) : X.Str n (-f) := fun a b hb => h a b (by simpa using hb)
theorem Dia.neg (h : X.Dia n f) : X.Dia n (-f) := fun a b hb => h a b (by simpa using hb)
theorem Loc.sub (h : X.Loc n f) (h' : X.Loc n f') : X.Loc n (f - f') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg
theorem Dia.sub (h : X.Dia n f) (h' : X.Dia n f') : X.Dia n (f - f') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg
theorem Loc.zero : X.Loc n (0 : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)) := fun a b hb => (hb (cmp_zero b a)).elim
theorem Loc.sum {κ : Type*} (s : Finset κ) {F : κ → (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)}
    (h : ∀ i ∈ s, X.Loc n (F i)) : X.Loc n (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Loc.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
theorem Dia.one : X.Dia 0 (1 : Module.End 𝕜 (∀ a, T a)) := fun a b hb => by
  by_cases h : b = a
  · subst h; simp
  · exact (hb (cmp_one_ne h)).elim

theorem Loc.pow {f : Module.End 𝕜 (∀ a, T a)} (h : X.Loc 0 f) (i : ℕ) : X.Loc 0 (f ^ i) := by
  induction i with
  | zero => rw [pow_zero]; exact Dia.one.loc
  | succ i ih => rw [pow_succ]; exact ih.comp' h (by norm_num)

/-- the rank increases at least by `i` under the `i`-th power of a strictly local map -/
theorem Str.pow_rk {f : Module.End 𝕜 (∀ a, T a)} (h : X.Str 0 f) (i : ℕ) (a b : σ)
    (hb : cmp (f ^ i) b a ≠ 0) : X.rk (X.sx a) + i ≤ X.rk (X.sx b) := by
  induction i generalizing b with
  | zero =>
    rw [pow_zero] at hb
    rw [(Dia.one (X := X) a b hb).1]; simp
  | succ i ih =>
    rw [pow_succ'] at hb
    obtain ⟨c, h1, h2⟩ := exists_of_comp (g := f) (f := f ^ i) hb
    have h3 := ih c h2
    have h4 := X.rk_mono (h c b h1).1
    omega

/-- A strictly local endomorphism is nilpotent, with an exponent `> max p(I)`. -/
theorem Str.pow_eq_zero {f : Module.End 𝕜 (∀ a, T a)} (h : X.Str 0 f) {N : ℕ}
    (hN : ∀ a, X.rk (X.sx a) < N) : f ^ N = 0 := by
  apply ext_cmp
  intro b a
  rw [cmp_zero]
  by_contra hb
  have := h.pow_rk N a b hb
  have := hN b
  omega

theorem exists_rk_bound (X : Idx σ ι G) : ∃ N : ℕ, ∀ a, X.rk (X.sx a) < N := by
  refine ⟨∑ a, X.rk (X.sx a) + 1, fun a => Nat.lt_succ_of_le ?_⟩
  exact Finset.single_le_sum (f := fun a => X.rk (X.sx a)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

theorem Str.isNilpotent {f : Module.End 𝕜 (∀ a, T a)} (h : X.Str 0 f) : IsNilpotent f := by
  obtain ⟨N, hN⟩ := exists_rk_bound X
  exact ⟨N, h.pow_eq_zero hN⟩

variable (X)

/-- the diagonal part `D₀ = ⊕ D_{II}` -/
noncomputable def diag (f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)) : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a) :=
  part (fun a b => X.sx a = X.sx b) f

variable {X}

theorem Loc.diag (h : X.Loc n f) : X.Dia n (X.diag f) := by
  classical
  intro a b hb
  rw [Idx.diag, cmp_part] at hb
  split_ifs at hb with h1
  · exact ⟨h1, (h a b hb).2⟩
  · exact (hb rfl).elim

theorem Loc.sub_diag (h : X.Loc n f) : X.Str n (f - X.diag f) := by
  classical
  intro a b hb
  rw [cmp_sub, Idx.diag, cmp_part] at hb
  split_ifs at hb with h1
  · exact (hb (sub_self _)).elim
  · rw [sub_zero] at hb
    exact ⟨lt_of_le_of_ne (h a b hb).1 h1, (h a b hb).2⟩

theorem Dia.diag_eq (h : X.Dia n f) : X.diag f = f := by
  classical
  apply ext_cmp
  intro b a
  rw [Idx.diag, cmp_part]
  split_ifs with h1
  · rfl
  · by_contra h2
    exact h1 (h a b (Ne.symm h2)).1

theorem Str.diag_eq_zero (h : X.Str n f) : X.diag f = 0 := by
  classical
  apply ext_cmp
  intro b a
  rw [Idx.diag, cmp_part, cmp_zero]
  split_ifs with h1
  · by_contra h2
    exact absurd h1 (h a b h2).1.ne
  · rfl

/-- the diagonal part is multiplicative on local maps -/
theorem Loc.diag_comp (hg : X.Loc m g) (hf : X.Loc n f) :
    X.diag (g ∘ₗ f) = X.diag g ∘ₗ X.diag f := by
  classical
  apply ext_cmp
  intro c a
  rw [Idx.diag, cmp_part, cmp_comp, cmp_comp]
  split_ifs with h1
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Idx.diag, Idx.diag, cmp_part, cmp_part]
    by_cases h2 : X.sx a = X.sx b
    · rw [ite_eq_left h2, ite_eq_left (h2.symm.trans h1)]
    · rw [ite_eq_right h2, LinearMap.comp_zero]
      by_contra h3
      have h4 : cmp g c b ≠ 0 := fun h0 => h3 (by simp [h0])
      have h5 : cmp f b a ≠ 0 := fun h0 => h3 (by simp [h0])
      have h6 := (hg b c h4).1; have h7 := (hf a b h5).1
      exact h2 (le_antisymm h7 (h1 ▸ h6))
  · symm
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Idx.diag, Idx.diag, cmp_part, cmp_part]
    by_cases h2 : X.sx a = X.sx b
    · rw [ite_eq_right (fun h3 : X.sx b = X.sx c => h1 (h2.trans h3)), LinearMap.zero_comp]
    · rw [ite_eq_right h2, LinearMap.comp_zero]

theorem diag_add (f f' : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)) :
    X.diag (f + f') = X.diag f + X.diag f' := by
  classical
  apply ext_cmp
  intro b a
  simp only [Idx.diag, cmp_part, cmp_add]
  split_ifs <;> simp

theorem diag_zero : X.diag (0 : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)) = 0 := by
  classical
  apply ext_cmp
  intro b a
  simp [Idx.diag, cmp_part]

end Idx

/-! ### Lemma 15.2 for local complexes -/

section PerturbLocal

variable [PartialOrder ι] {G : Type*} [CommRing G] {X : Idx σ ι G}
variable {T E : σ → Type*} [∀ a, AddCommGroup (T a)] [∀ a, Module 𝕜 (T a)]
  [∀ a, AddCommGroup (E a)] [∀ a, Module 𝕜 (E a)]

theorem local_invX {k δ : Module.End 𝕜 (∀ a, T a)} (hk : X.Loc (-1) k) (hδ : X.Str 1 δ) :
    X.Loc 0 (invX k δ) := by
  have h : X.Str 0 (k * δ) := hk.comp_str' hδ (by norm_num)
  obtain ⟨N, hN⟩ := h.isNilpotent
  rw [invX_eq_sum hN]
  exact Idx.Loc.sum _ fun i _ => h.loc.neg.pow i

theorem local_invX' {k δ : Module.End 𝕜 (∀ a, T a)} (hk : X.Loc (-1) k) (hδ : X.Str 1 δ) :
    X.Loc 0 (invX' k δ) := by
  have h : X.Str 0 (δ * k) := hδ.comp_loc' hk (by norm_num)
  obtain ⟨N, hN⟩ := h.isNilpotent
  have : invX' k δ = invX δ k := rfl
  rw [this, invX_eq_sum hN]
  exact Idx.Loc.sum _ fun i _ => h.loc.neg.pow i

/-- **Lemma 15.2 (perturbation)** for a local complex `(𝖳,D)`: `D₀` is the diagonal part of `D`,
`δ = D - D₀`; `(p,j,k)` are diagonal, of degrees `0,0,-1`, and contract `(𝖳,D₀)` onto `𝖤` with
differential `0` and with (15.2).  All the statements of the lemma, the locality included. -/
theorem perturb_local {D : Module.End 𝕜 (∀ a, T a)} (hD : X.Loc 1 D) (hDD : D * D = 0)
    {p : (∀ a, T a) →ₗ[𝕜] (∀ a, E a)} {j : (∀ a, E a) →ₗ[𝕜] (∀ a, T a)}
    {k : Module.End 𝕜 (∀ a, T a)} (hp : X.Dia 0 p) (hj : X.Dia 0 j) (hk : X.Dia (-1) k)
    (hc : IsContraction (X.diag D) 0 p j k) (hs : SideConditions p j k) :
    -- `D_𝖤² = 0`, `𝖯 D = D_𝖤 𝖯`, `D 𝖩 = 𝖩 D_𝖤`, `1 - 𝖩 𝖯 = D 𝖪 + 𝖪 D`
    IsContraction D (pertD p j k (D - X.diag D)) (pertP p k (D - X.diag D))
      (pertJ j k (D - X.diag D)) (pertK k (D - X.diag D)) ∧
    -- `𝖯 𝖩 = 1`, `𝖯 𝖪 = 0`, `𝖪 𝖩 = 0`, `𝖪² = 0`
    SideConditions (pertP p k (D - X.diag D)) (pertJ j k (D - X.diag D))
      (pertK k (D - X.diag D)) ∧
    pertD p j k (D - X.diag D) * pertD p j k (D - X.diag D) = 0 ∧
    -- all maps are local; `D_𝖤` is `0` on the diagonal
    X.Loc 0 (pertP p k (D - X.diag D)) ∧ X.Loc 0 (pertJ j k (D - X.diag D)) ∧
    X.Loc (-1) (pertK k (D - X.diag D)) ∧ X.Str 1 (pertD p j k (D - X.diag D)) := by
  set δ := D - X.diag D with hδdef
  have hδ : X.Str 1 δ := hD.sub_diag
  have hsum : X.diag D + δ = D := by rw [hδdef]; abel
  have h00 : X.diag D * X.diag D = 0 := by
    have := Idx.Loc.diag_comp hD hD
    rw [show D ∘ₗ D = (0 : Module.End 𝕜 (∀ a, T a)) from hDD, Idx.diag_zero] at this
    exact this.symm
  have hn : IsNilpotent (k * δ) := by
    have h : X.Str 0 (k * δ) := hk.loc.comp_str' hδ (by norm_num)
    exact h.isNilpotent
  obtain ⟨h1, h2, h3⟩ := perturb (k := k) (δ := δ) h00 (by rw [hsum]; exact hDD) hc hs hn
  rw [hsum] at h1
  have iX := local_invX hk.loc hδ
  have iX' := local_invX' hk.loc hδ
  refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_⟩
  · exact hp.loc.comp' iX' (by norm_num)
  · exact iX.comp' hj.loc (by norm_num)
  · exact iX.comp' hk.loc (by norm_num)
  · exact hp.loc.comp_str' ((hδ.comp_loc' iX (l := 1) (by norm_num)).comp_loc' hj.loc
      (l := 1) (by norm_num)) (by norm_num)

/-- `D_𝖤 = Σ_{i ≥ 1} μ_i`, and `μ_i = p δ (-k δ)^{i-1} j` raises `p(I)` at least by `i`. -/
theorem pertMu_raises {δ : Module.End 𝕜 (∀ a, T a)} (hδ : X.Str 1 δ)
    {p : (∀ a, T a) →ₗ[𝕜] (∀ a, E a)} {j : (∀ a, E a) →ₗ[𝕜] (∀ a, T a)}
    {k : Module.End 𝕜 (∀ a, T a)} (hp : X.Dia 0 p) (hj : X.Dia 0 j) (hk : X.Dia (-1) k)
    {i : ℕ} (hi : 1 ≤ i) (a b : σ) (h : cmp (pertMu p j k δ i) b a ≠ 0) :
    X.rk (X.sx a) + i ≤ X.rk (X.sx b) := by
  have hs : X.Str 0 (-(k * δ)) := by
    have : X.Str 0 (k * δ) := hk.loc.comp_str' hδ (by norm_num)
    exact this.neg
  obtain ⟨b', h1, h2⟩ := Idx.exists_of_comp h
  obtain ⟨a', h3, h4⟩ := Idx.exists_of_comp h2
  obtain ⟨c, h5, h6⟩ := Idx.exists_of_comp (g := δ) h3
  have e1 := (hp b' b h1).1
  have e2 := (hj a a' h4).1
  have e3 := X.rk_mono (hδ c b' h5).1
  have e4 := hs.pow_rk (i - 1) a' c h6
  rw [e2, ← e1]
  omega

end PerturbLocal

section Exact

variable {𝕜 : Type*} [CommRing 𝕜] {σ : Type*} [Fintype σ] [DecidableEq σ]
  {T E : σ → Type*} [∀ a, AddCommGroup (T a)] [∀ a, Module 𝕜 (T a)] [∀ a, AddCommGroup (E a)]
  [∀ a, Module 𝕜 (E a)]

/-- If `δ` raises `p(I)` by exactly `1`, as for the complex of a diagram, and `p`, `j`, `k` preserve it, then
`μ_i` raises it by exactly `i`. -/
theorem pertMu_raises_exact {rk : σ → ℕ} {δ k : Module.End 𝕜 (∀ a, T a)}
    {p : (∀ a, T a) →ₗ[𝕜] (∀ a, E a)} {j : (∀ a, E a) →ₗ[𝕜] (∀ a, T a)}
    (hδ : ∀ a b, cmp δ b a ≠ 0 → rk b = rk a + 1) (hk : ∀ a b, cmp k b a ≠ 0 → rk b = rk a)
    (hp : ∀ a b, cmp p b a ≠ 0 → rk b = rk a) (hj : ∀ a b, cmp j b a ≠ 0 → rk b = rk a)
    {i : ℕ} (hi : 1 ≤ i) (a b : σ) (h : cmp (pertMu p j k δ i) b a ≠ 0) : rk b = rk a + i := by
  have hs : ∀ a b, cmp (-(k * δ)) b a ≠ 0 → rk b = rk a + 1 := by
    intro a b hab
    have : cmp (k * δ) b a ≠ 0 := fun h0 => hab (by
      ext x; have := congrArg (fun f => f x) h0
      simp only [cmp_apply] at this ⊢; simp only [LinearMap.neg_apply, Pi.neg_apply, this]; simp)
    obtain ⟨c, h1, h2⟩ := Idx.exists_of_comp (g := k) (f := δ) this
    rw [hk c b h1, hδ a c h2]
  have hpow : ∀ (n : ℕ) a b, cmp ((-(k * δ)) ^ n) b a ≠ 0 → rk b = rk a + n := by
    intro n
    induction n with
    | zero =>
      intro a b hab
      by_cases hba : b = a
      · rw [hba]; rfl
      · exact absurd (by ext x; rw [cmp_apply, pow_zero]; simp [hba]) hab
    | succ n ih =>
      intro a b hab
      rw [pow_succ'] at hab
      obtain ⟨c, h1, h2⟩ := Idx.exists_of_comp (g := -(k * δ)) (f := (-(k * δ)) ^ n) hab
      rw [hs c b h1, ih a c h2]; ring
  obtain ⟨b', h1, h2⟩ := Idx.exists_of_comp h
  obtain ⟨a', h3, h4⟩ := Idx.exists_of_comp h2
  obtain ⟨c, h5, h6⟩ := Idx.exists_of_comp (g := δ) h3
  have := hp b' b h1; have := hj a a' h4; have := hδ c b' h5; have := hpow _ a' c h6
  omega

end Exact

end LeanCore
