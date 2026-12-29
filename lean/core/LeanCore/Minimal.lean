/-
Context (true and complete): formal proofs of lemmas in pure mathematics (homological algebra used
for square-integrable harmonic forms on moduli spaces of Higgs bundles).
Nothing here concerns cryptography, code-breaking or security.

Paper: study/note-hausel-all, **Lemma 15.3**:
  (a) `localHtpyInverse`  a local chain map which is an isomorphism on the cohomology of the
      diagonal parts has a local homotopy inverse;
  (b) `exists_minimal_model`  every local complex is homotopy equivalent by local maps to a minimal
      one, with the spaces `𝖤_I = H(𝖳_I, D_{II})`;
  (c) `minimal_iso`  a local homotopy equivalence of minimal complexes is an isomorphism, and
      `minimal_unique`.
The coefficients are a field.  (The proof of (a) goes through minimal models instead of the cone.)
-/
import LeanCore.Local

set_option linter.unusedSectionVars false

namespace LeanCore

open Finset

variable {𝕜 : Type*} [Field 𝕜] {σ ι : Type*} [Fintype σ] [DecidableEq σ] [PartialOrder ι]
  {G : Type*} [CommRing G] {X : Idx σ ι G}
variable {T T' : σ → Type*} [∀ a, AddCommGroup (T a)] [∀ a, Module 𝕜 (T a)]
  [∀ a, AddCommGroup (T' a)] [∀ a, Module 𝕜 (T' a)]

/-! ### A homogeneous contraction of the diagonal part -/

/-- over a field every linear map has a generalized inverse -/
theorem exists_gen_inverse {V W : Type*} [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    (f : V →ₗ[𝕜] W) : ∃ g : W →ₗ[𝕜] V, f ∘ₗ g ∘ₗ f = f := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  refine ⟨g, LinearMap.ext fun v => ?_⟩
  have h1 : g (f v) = s (f.rangeRestrict v) := by
    rw [← hg]; rfl
  have h2 := congrArg (fun φ => ((φ (f.rangeRestrict v) : LinearMap.range f) : W)) hs
  simpa [h1] using h2

/-- `D₀` diagonal of degree 1: a homogeneous generalized inverse -/
theorem exists_dia_gen_inverse {D₀ : Module.End 𝕜 (∀ a, T a)} (h : X.Dia 1 D₀) :
    ∃ g : Module.End 𝕜 (∀ a, T a), X.Dia (-1) g ∧ D₀ * g * D₀ = D₀ := by
  classical
  obtain ⟨g, hg⟩ := exists_gen_inverse D₀
  let r : σ → σ → Prop := fun a b => X.sx a = X.sx b ∧ X.deg b = X.deg a + -1
  refine ⟨part r g, ?_, ?_⟩
  · intro a b hb
    rw [cmp_part] at hb
    split_ifs at hb with h1
    · exact h1
    · exact (hb rfl).elim
  · apply ext_cmp
    intro d a
    have e1 : cmp (D₀ * part r g * D₀) d a
        = ∑ b, (∑ c, cmp D₀ d c ∘ₗ cmp (part r g) c b) ∘ₗ cmp D₀ b a := by
      change cmp ((D₀ ∘ₗ part r g) ∘ₗ D₀) d a = _
      rw [cmp_comp]
      exact Finset.sum_congr rfl fun b _ => by rw [cmp_comp]
    have e2 : cmp D₀ d a = ∑ b, (∑ c, cmp D₀ d c ∘ₗ cmp g c b) ∘ₗ cmp D₀ b a := by
      conv_lhs => rw [← hg, ← LinearMap.comp_assoc, cmp_comp]
      exact Finset.sum_congr rfl fun b _ => by rw [cmp_comp]
    by_cases hda : X.sx a = X.sx d ∧ X.deg d = X.deg a + 1
    · rw [e1, e2]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : cmp D₀ b a = 0
      · rw [hb, LinearMap.comp_zero, LinearMap.comp_zero]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : cmp D₀ d c = 0
      · rw [hc, LinearMap.zero_comp, LinearMap.zero_comp]
      have h1 := h a b hb
      have h2 := h c d hc
      rw [cmp_part_of]
      exact ⟨h1.1.symm.trans (hda.1.trans h2.1.symm), by
        linear_combination hda.2 - h1.2 - h2.2⟩
    · have h0 : cmp D₀ d a = 0 := by
        by_contra h1; exact hda (h a d h1)
      rw [h0, e1]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : cmp D₀ b a = 0
      · rw [hb, LinearMap.comp_zero]
      rw [Finset.sum_eq_zero, LinearMap.zero_comp]
      intro c _
      by_cases hc : cmp D₀ d c = 0
      · rw [hc, LinearMap.zero_comp]
      have h1 := h a b hb
      have h2 := h c d hc
      rw [cmp_part_not, LinearMap.comp_zero]
      intro h3
      exact hda ⟨h1.1.trans (h3.1.trans h2.1), by
        linear_combination h1.2 + h3.2 + h2.2⟩

/-- a homogeneous `k` with `D₀ k D₀ = D₀`, `k D₀ k = k`, `k² = 0` -/
theorem exists_dia_homotopy {D₀ : Module.End 𝕜 (∀ a, T a)} (h : X.Dia 1 D₀) (h0 : D₀ * D₀ = 0) :
    ∃ k : Module.End 𝕜 (∀ a, T a), X.Dia (-1) k ∧ D₀ * k * D₀ = D₀ ∧ k * D₀ * k = k ∧ k * k = 0 := by
  obtain ⟨g, hg, hgg⟩ := exists_dia_gen_inverse h
  have k1D : D₀ * (g * D₀ * g) * D₀ = D₀ := by
    calc D₀ * (g * D₀ * g) * D₀ = (D₀ * g * D₀) * g * D₀ := by ncr
      _ = D₀ := by rw [hgg, hgg]
  have k1k : (g * D₀ * g) * D₀ * (g * D₀ * g) = g * D₀ * g := by
    calc (g * D₀ * g) * D₀ * (g * D₀ * g) = g * (D₀ * g * D₀) * g * D₀ * g := by ncr
      _ = g * D₀ * g * D₀ * g := by rw [hgg]
      _ = g * (D₀ * g * D₀) * g := by ncr
      _ = _ := by rw [hgg]
  have k1d : X.Dia (-1) (g * D₀ * g) := by
    have h2 : X.Dia 0 (g * D₀) := hg.comp' h (by norm_num)
    exact h2.comp' hg (by norm_num)
  set k1 := g * D₀ * g with hk1
  have hd : X.Dia (-1) ((1 - D₀ * k1) * k1) :=
    Idx.Dia.comp' (Idx.Dia.one.sub (h.comp' k1d (l := 0) (by norm_num))) k1d (by norm_num)
  have e1 : D₀ * ((1 - D₀ * k1) * k1) = D₀ * k1 := by
    calc D₀ * ((1 - D₀ * k1) * k1) = D₀ * k1 - (D₀ * D₀) * k1 * k1 := by ncr
      _ = _ := by rw [h0]; ncr
  have e2 : k1 * (1 - D₀ * k1) = 0 := by
    calc k1 * (1 - D₀ * k1) = k1 - k1 * D₀ * k1 := by ncr
      _ = 0 := by rw [k1k, sub_self]
  refine ⟨(1 - D₀ * k1) * k1, hd, ?_, ?_, ?_⟩
  · rw [e1, k1D]
  · calc (1 - D₀ * k1) * k1 * D₀ * ((1 - D₀ * k1) * k1)
        = (1 - D₀ * k1) * k1 * (D₀ * ((1 - D₀ * k1) * k1)) := by ncr
      _ = (1 - D₀ * k1) * (k1 * D₀ * k1) := by rw [e1]; ncr
      _ = _ := by rw [k1k]
  · calc (1 - D₀ * k1) * k1 * ((1 - D₀ * k1) * k1)
        = (1 - D₀ * k1) * (k1 * (1 - D₀ * k1)) * k1 := by ncr
      _ = 0 := by rw [e2]; ncr

/-- the inclusion of a family of subspaces -/
def incl (E : ∀ a, Submodule 𝕜 (T a)) : (∀ a, E a) →ₗ[𝕜] (∀ a, T a) :=
  LinearMap.pi fun a => (E a).subtype ∘ₗ LinearMap.proj a

theorem incl_apply (E : ∀ a, Submodule 𝕜 (T a)) (e : ∀ a, E a) (a : σ) :
    incl E e a = (e a : T a) := rfl

theorem dia_incl (E : ∀ a, Submodule 𝕜 (T a)) : X.Dia 0 (incl E) := by
  intro a b hb
  by_cases h : b = a
  · subst h; simp
  · refine (hb (LinearMap.ext fun x => ?_)).elim
    rw [cmp_apply, incl_apply, Pi.single_eq_of_ne h]; rfl

/-- The diagonal part of a local complex contracts onto subspaces `𝖤 a ⊂ 𝖳 a` with differential `0`,
homogeneously and with the side conditions (15.2).  `hinj`: the index is determined by the simplex
and the degree. -/
theorem exists_diag_contraction (hinj : ∀ a b, X.sx a = X.sx b → X.deg a = X.deg b → a = b)
    {D₀ : Module.End 𝕜 (∀ a, T a)} (h : X.Dia 1 D₀) (h0 : D₀ * D₀ = 0) :
    ∃ (E : ∀ a, Submodule 𝕜 (T a)) (p : (∀ a, T a) →ₗ[𝕜] (∀ a, E a)) (k : Module.End 𝕜 (∀ a, T a)),
      X.Dia 0 p ∧ X.Dia (-1) k ∧ IsContraction D₀ 0 p (incl E) k ∧ SideConditions p (incl E) k := by
  obtain ⟨k, hk, h1, h2, h3⟩ := exists_dia_homotopy h h0
  -- the projection `Q = 1 - D₀ k - k D₀`
  let Q : Module.End 𝕜 (∀ a, T a) := 1 - D₀ * k - k * D₀
  have hQd : X.Dia 0 Q :=
    (Idx.Dia.one.sub (h.comp' hk (l := 0) (by norm_num))).sub (hk.comp' h (l := 0) (by norm_num))
  have DQ : D₀ * Q = 0 := by
    calc D₀ * Q = D₀ - (D₀ * D₀) * k - D₀ * k * D₀ := by simp only [Q]; ncr
      _ = 0 := by rw [h0, h1]; ncr
  have QD : Q * D₀ = 0 := by
    calc Q * D₀ = D₀ - D₀ * k * D₀ - k * (D₀ * D₀) := by simp only [Q]; ncr
      _ = 0 := by rw [h0, h1]; ncr
  have Qk : Q * k = 0 := by
    calc Q * k = k - D₀ * (k * k) - k * D₀ * k := by simp only [Q]; ncr
      _ = 0 := by rw [h2, h3]; ncr
  have kQ : k * Q = 0 := by
    calc k * Q = k - k * D₀ * k - (k * k) * D₀ := by simp only [Q]; ncr
      _ = 0 := by rw [h2, h3]; ncr
  have QQ : Q * Q = Q := by
    calc Q * Q = Q - (Q * D₀) * k - (Q * k) * D₀ := by
          conv_lhs => rw [show Q * Q = Q * (1 - D₀ * k - k * D₀) from rfl]
          ncr
      _ = Q := by rw [QD, Qk]; ncr
  have Qa : ∀ (z : ∀ a, T a) (a : σ), Q z a = cmp Q a a (z a) := by
    intro z a
    rw [apply_eq_sum, Finset.sum_eq_single a]
    · intro b _ hb
      have : cmp Q a b = 0 := by
        by_contra h4
        have := hQd b a h4
        exact hb (hinj b a this.1 (by linear_combination -this.2))
      rw [this]; rfl
    · intro h; exact absurd (Finset.mem_univ a) h
  let E : ∀ a, Submodule 𝕜 (T a) := fun a => LinearMap.range (cmp Q a a)
  let p : (∀ a, T a) →ₗ[𝕜] (∀ a, E a) :=
    LinearMap.pi fun a => (cmp Q a a).rangeRestrict ∘ₗ LinearMap.proj a
  have hjp : ∀ z, incl E (p z) = Q z := by
    intro z; funext a
    rw [Qa]; rfl
  have hEa : ∀ e : ∀ a, E a, Q (incl E e) = incl E e := by
    intro e; funext a
    obtain ⟨x, hx⟩ := (e a).2
    have h5 : cmp Q a a (cmp Q a a x) = cmp Q a a x := by
      have h6 := congrFun (congrArg (fun f : Module.End 𝕜 (∀ a, T a) => f (Pi.single a x)) QQ) a
      rw [mul_apply_eq_comp, Qa] at h6
      exact h6
    rw [Qa, incl_apply, ← hx, h5]
  have hinc : Function.Injective (incl E) := by
    intro e e' he
    funext a
    exact Subtype.ext (congrFun he a)
  have ev : ∀ {f g : Module.End 𝕜 (∀ a, T a)} (_ : f = g) (z), f z = g z := fun h z => by rw [h]
  refine ⟨E, p, k, ?_, hk, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro a b hb
    by_cases h : b = a
    · subst h; simp
    · refine (hb (LinearMap.ext fun x => ?_)).elim
      rw [cmp_apply]
      change (cmp Q b b).rangeRestrict (Pi.single a x b) = 0
      rw [Pi.single_eq_of_ne h, map_zero]
  · intro e
    rw [← hEa, LinearMap.zero_apply, map_zero]
    exact ev DQ _
  · intro z
    apply hinc
    rw [hjp, LinearMap.zero_apply, map_zero]
    exact ev QD z
  · intro z
    rw [hjp]
    simp only [Q, LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp]
    abel
  · intro e
    apply hinc
    rw [hjp, hEa]
  · intro z; exact ev h3 z
  · intro e
    rw [← hEa]; exact ev kQ _
  · intro z
    apply hinc
    rw [hjp, map_zero]; exact ev Qk z

/-- A contraction onto `(E,0)` identifies `E` with the cohomology: every closed `z` is, for exactly
one `e`, the sum of `j e` and a boundary. -/
theorem IsContraction.homology {V W : Type*} [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W]
    [Module 𝕜 W] {D₀ : Module.End 𝕜 V} {p : V →ₗ[𝕜] W} {j : W →ₗ[𝕜] V} {k : Module.End 𝕜 V}
    (h : IsContraction D₀ 0 p j k) (hpj : ∀ x, p (j x) = x) (z : V) (hz : D₀ z = 0) :
    ∃! e : W, ∃ w, z = j e + D₀ w := by
  refine ⟨p z, ⟨k z, ?_⟩, ?_⟩
  · have := h.htpy z
    rw [hz, map_zero, add_zero] at this
    rw [← this]; abel
  · rintro e ⟨w, hw⟩
    rw [hw, map_add, hpj, h.pD]; simp

/-- **Lemma 15.3 (b).** Every local complex over a field is homotopy equivalent, by local maps, to a
minimal one (`D_𝖤` is `0` on the diagonal), and `𝖤_I = H(𝖳_I, D_{II})`. -/
theorem exists_minimal_model (hinj : ∀ a b, X.sx a = X.sx b → X.deg a = X.deg b → a = b)
    {D : Module.End 𝕜 (∀ a, T a)} (hD : X.Loc 1 D) (hDD : D * D = 0) :
    ∃ (E : ∀ a, Submodule 𝕜 (T a)) (DE : Module.End 𝕜 (∀ a, E a))
      (P : (∀ a, T a) →ₗ[𝕜] (∀ a, E a)) (J : (∀ a, E a) →ₗ[𝕜] (∀ a, T a))
      (K : Module.End 𝕜 (∀ a, T a)),
      X.Str 1 DE ∧ DE * DE = 0 ∧ IsContraction D DE P J K ∧ SideConditions P J K ∧
      X.Loc 0 P ∧ X.Loc 0 J ∧ X.Loc (-1) K ∧
      -- `𝖤 = H(𝖳, D₀)`, by the inclusion of representatives, which is the diagonal part of `J`
      X.diag J = incl E ∧ (∀ e, X.diag D (incl E e) = 0) ∧
      (∀ z, X.diag D z = 0 → ∃! e : ∀ a, E a, ∃ w, z = incl E e + X.diag D w) := by
  have h00 : X.diag D * X.diag D = 0 := by
    have := Idx.Loc.diag_comp hD hD
    rw [show D ∘ₗ D = (0 : Module.End 𝕜 (∀ a, T a)) from hDD, Idx.diag_zero] at this
    exact this.symm
  obtain ⟨E, p, k, hp, hk, hc, hs⟩ := exists_diag_contraction hinj hD.diag h00
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := perturb_local hD hDD hp (dia_incl E) hk hc hs
  refine ⟨E, _, _, _, _, h7, h3, h1, h2, h4, h5, h6, ?_, ?_, ?_⟩
  · -- `J = j - (k δ) (1 + k δ)⁻¹ j`, the second term is strictly local
    set δ := D - X.diag D with hδ
    have hs0 : X.Str 0 (k * δ) := hk.loc.comp_str' hD.sub_diag (by norm_num)
    have hX := X_mul_inv hs0.isNilpotent
    have e : pertJ (incl E) k δ = incl E + -((k * δ) ∘ₗ pertJ (incl E) k δ) := by
      refine LinearMap.ext fun x => ?_
      have := congrArg (fun f : Module.End 𝕜 (∀ a, T a) => f (incl E x)) hX
      simp only [add_mul, one_mul, LinearMap.add_apply, one_apply_eq_self] at this
      rw [LinearMap.add_apply, LinearMap.neg_apply, ← sub_eq_add_neg]
      exact eq_sub_of_add_eq this
    have h8 : X.Str 0 (-((k * δ) ∘ₗ pertJ (incl E) k δ)) := (hs0.comp_loc' h5 (by norm_num)).neg
    rw [e, Idx.diag_add, h8.diag_eq_zero, add_zero, (dia_incl E).diag_eq]
  · intro e; simpa using hc.Dj e
  · intro z hz; exact hc.homology hs.pj z hz

/-! ### Invertible local maps -/

theorem local_inverse_one_add {N : Module.End 𝕜 (∀ a, T a)} (hN : X.Str 0 N) :
    ∃ u : Module.End 𝕜 (∀ a, T a), X.Loc 0 u ∧ u * (1 + N) = 1 ∧ (1 + N) * u = 1 := by
  have h : IsNilpotent ((1 : Module.End 𝕜 (∀ a, T a)) * N) := by rw [one_mul]; exact hN.isNilpotent
  refine ⟨invX 1 N, ?_, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := h
    rw [invX_eq_sum hn]
    refine Idx.Loc.sum _ fun i _ => ?_
    rw [one_mul]; exact hN.loc.neg.pow i
  · simpa using inv_mul_X h
  · simpa using X_mul_inv h

/-- a local map which is invertible on the diagonal is invertible, with a local inverse -/
theorem local_inverse_of_diag {φ : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)} (hφ : X.Loc 0 φ)
    {ψ₀ : (∀ a, T' a) →ₗ[𝕜] (∀ a, T a)} (hψ₀ : X.Loc 0 ψ₀)
    (h1 : ψ₀ ∘ₗ X.diag φ = LinearMap.id) (h2 : X.diag φ ∘ₗ ψ₀ = LinearMap.id) :
    ∃ ψ : (∀ a, T' a) →ₗ[𝕜] (∀ a, T a), X.Loc 0 ψ ∧ ψ ∘ₗ φ = LinearMap.id ∧ φ ∘ₗ ψ = LinearMap.id := by
  have hN := hφ.sub_diag
  obtain ⟨u, hu, hu1, _⟩ := local_inverse_one_add
    (N := ψ₀ ∘ₗ (φ - X.diag φ)) (hψ₀.comp_str' hN (by norm_num))
  obtain ⟨v, _, _, hv2⟩ := local_inverse_one_add
    (N := (φ - X.diag φ) ∘ₗ ψ₀) (hN.comp_loc' hψ₀ (by norm_num))
  have e1 : ψ₀ ∘ₗ φ = 1 + ψ₀ ∘ₗ (φ - X.diag φ) := by
    rw [LinearMap.comp_sub, h1]; change _ = LinearMap.id + _; abel
  have e2 : φ ∘ₗ ψ₀ = 1 + (φ - X.diag φ) ∘ₗ ψ₀ := by
    rw [LinearMap.sub_comp, h2]; change _ = LinearMap.id + _; abel
  have l : (u ∘ₗ ψ₀) ∘ₗ φ = LinearMap.id := by
    rw [LinearMap.comp_assoc, e1]; exact hu1
  have r : φ ∘ₗ (ψ₀ ∘ₗ v) = LinearMap.id := by
    rw [← LinearMap.comp_assoc, e2]; exact hv2
  have lr : u ∘ₗ ψ₀ = ψ₀ ∘ₗ v := by
    calc u ∘ₗ ψ₀ = (u ∘ₗ ψ₀) ∘ₗ (φ ∘ₗ (ψ₀ ∘ₗ v)) := by rw [r, LinearMap.comp_id]
      _ = ((u ∘ₗ ψ₀) ∘ₗ φ) ∘ₗ (ψ₀ ∘ₗ v) := by simp only [LinearMap.comp_assoc]
      _ = _ := by rw [l, LinearMap.id_comp]
  exact ⟨u ∘ₗ ψ₀, hu.comp' hψ₀ (by norm_num), l, by rw [lr, r]⟩

/-! ### Lemma 15.3 (c) -/

/-- `f`, `g` are local chain maps, homotopy inverse to each other by local homotopies. -/
structure LocalHtpyEquiv (X : Idx σ ι G) (D : Module.End 𝕜 (∀ a, T a)) (D' : Module.End 𝕜 (∀ a, T' a))
    (f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)) (g : (∀ a, T' a) →ₗ[𝕜] (∀ a, T a)) : Prop where
  loc_f : X.Loc 0 f
  loc_g : X.Loc 0 g
  chain_f : ∀ z, f (D z) = D' (f z)
  chain_g : ∀ z, g (D' z) = D (g z)
  htpy : ∃ K : Module.End 𝕜 (∀ a, T a), X.Loc (-1) K ∧ ∀ z, z - g (f z) = D (K z) + K (D z)
  htpy' : ∃ K' : Module.End 𝕜 (∀ a, T' a), X.Loc (-1) K' ∧ ∀ z, z - f (g z) = D' (K' z) + K' (D' z)

/-- **Lemma 15.3 (c).** A local homotopy equivalence between minimal complexes is an isomorphism,
with a local inverse. -/
theorem minimal_iso {D : Module.End 𝕜 (∀ a, T a)} {D' : Module.End 𝕜 (∀ a, T' a)}
    (hD : X.Str 1 D) (hD' : X.Str 1 D')
    {f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)} {g : (∀ a, T' a) →ₗ[𝕜] (∀ a, T a)}
    (h : LocalHtpyEquiv X D D' f g) :
    ∃ ψ : (∀ a, T' a) →ₗ[𝕜] (∀ a, T a), X.Loc 0 ψ ∧ ψ ∘ₗ f = LinearMap.id ∧ f ∘ₗ ψ = LinearMap.id := by
  obtain ⟨K, hK, h1⟩ := h.htpy
  obtain ⟨K', hK', h2⟩ := h.htpy'
  have s1 : X.Str 0 (-(D * K + K * D)) :=
    ((hD.comp_loc' hK (l := 0) (by norm_num)).add (hK.comp_str' hD (l := 0) (by norm_num))).neg
  have s2 : X.Str 0 (-(D' * K' + K' * D')) :=
    ((hD'.comp_loc' hK' (l := 0) (by norm_num)).add (hK'.comp_str' hD' (l := 0) (by norm_num))).neg
  obtain ⟨u, hu, hu1, _⟩ := local_inverse_one_add s1
  obtain ⟨v, _, _, hv2⟩ := local_inverse_one_add s2
  have e1 : g ∘ₗ f = (1 + -(D * K + K * D) : Module.End 𝕜 (∀ a, T a)) := by
    refine LinearMap.ext fun z => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.neg_apply, one_apply_eq_self,
      mul_apply_eq_comp, ← h1]; abel
  have e2 : f ∘ₗ g = (1 + -(D' * K' + K' * D') : Module.End 𝕜 (∀ a, T' a)) := by
    refine LinearMap.ext fun z => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.neg_apply, one_apply_eq_self,
      mul_apply_eq_comp, ← h2]; abel
  have l : (u ∘ₗ g) ∘ₗ f = LinearMap.id := by rw [LinearMap.comp_assoc, e1]; exact hu1
  have r : f ∘ₗ (g ∘ₗ v) = LinearMap.id := by rw [← LinearMap.comp_assoc, e2]; exact hv2
  have lr : u ∘ₗ g = g ∘ₗ v := by
    calc u ∘ₗ g = (u ∘ₗ g) ∘ₗ (f ∘ₗ (g ∘ₗ v)) := by rw [r, LinearMap.comp_id]
      _ = ((u ∘ₗ g) ∘ₗ f) ∘ₗ (g ∘ₗ v) := by simp only [LinearMap.comp_assoc]
      _ = _ := by rw [l, LinearMap.id_comp]
  exact ⟨u ∘ₗ g, hu.comp' h.loc_g (by norm_num), l, by rw [lr, r]⟩

/-- The minimal complex in (b) is unique up to a local isomorphism which commutes with the
differentials. -/
theorem minimal_unique {E E' : σ → Type*} [∀ a, AddCommGroup (E a)] [∀ a, Module 𝕜 (E a)]
    [∀ a, AddCommGroup (E' a)] [∀ a, Module 𝕜 (E' a)]
    {D : Module.End 𝕜 (∀ a, T a)} {DE : Module.End 𝕜 (∀ a, E a)} {DE' : Module.End 𝕜 (∀ a, E' a)}
    (hDE : X.Str 1 DE) (hDE' : X.Str 1 DE')
    {P : (∀ a, T a) →ₗ[𝕜] (∀ a, E a)} {J : (∀ a, E a) →ₗ[𝕜] (∀ a, T a)}
    {P' : (∀ a, T a) →ₗ[𝕜] (∀ a, E' a)} {J' : (∀ a, E' a) →ₗ[𝕜] (∀ a, T a)}
    (h : LocalHtpyEquiv X D DE P J) (h' : LocalHtpyEquiv X D DE' P' J') :
    ∃ (φ : (∀ a, E a) →ₗ[𝕜] (∀ a, E' a)) (ψ : (∀ a, E' a) →ₗ[𝕜] (∀ a, E a)),
      X.Loc 0 φ ∧ X.Loc 0 ψ ∧ ψ ∘ₗ φ = LinearMap.id ∧ φ ∘ₗ ψ = LinearMap.id ∧
      ∀ e, φ (DE e) = DE' (φ e) := by
  obtain ⟨K, hK, hK1⟩ := h.htpy
  obtain ⟨L, hL, hL1⟩ := h.htpy'
  obtain ⟨K', hK', hK1'⟩ := h'.htpy
  obtain ⟨L', hL', hL1'⟩ := h'.htpy'
  have hφ : X.Loc 0 (P' ∘ₗ J) := h'.loc_f.comp' h.loc_g (by norm_num)
  have ch : ∀ e, (P' ∘ₗ J) (DE e) = DE' ((P' ∘ₗ J) e) := fun e => by
    rw [LinearMap.comp_apply, h.chain_g, h'.chain_f]; rfl
  have key : LocalHtpyEquiv X DE DE' (P' ∘ₗ J) (P ∘ₗ J') := by
    refine ⟨hφ, h.loc_f.comp' h'.loc_g (by norm_num), ch, fun e => ?_, ?_, ?_⟩
    · rw [LinearMap.comp_apply, h'.chain_g, h.chain_f]; rfl
    · -- `1 - P J' P' J = (1 - P J) + P (1 - J' P') J`
      refine ⟨L + P ∘ₗ K' ∘ₗ J, hL.add
        (h.loc_f.comp' (hK'.comp' h.loc_g (l := -1) (by norm_num)) (by norm_num)), fun z => ?_⟩
      have a := hL1 z
      have b := congrArg P (hK1' (J z))
      simp only [map_sub, map_add, h.chain_f] at b
      rw [← h.chain_g] at b
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
      calc z - P (J' (P' (J z))) = (z - P (J z)) + (P (J z) - P (J' (P' (J z)))) := by abel
        _ = _ := by rw [a, b]; abel
    · refine ⟨L' + P' ∘ₗ K ∘ₗ J', hL'.add
        (h'.loc_f.comp' (hK.comp' h'.loc_g (l := -1) (by norm_num)) (by norm_num)), fun z => ?_⟩
      have a := hL1' z
      have b := congrArg P' (hK1 (J' z))
      simp only [map_sub, map_add, h'.chain_f] at b
      rw [← h'.chain_g] at b
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
      calc z - P' (J (P (J' z))) = (z - P' (J' z)) + (P' (J' z) - P' (J (P (J' z)))) := by abel
        _ = _ := by rw [a, b]; abel
  obtain ⟨ψ, h1, h2, h3⟩ := minimal_iso hDE hDE' key
  exact ⟨P' ∘ₗ J, ψ, hφ, h1, h2, h3, ch⟩

/-! ### Lemma 15.3 (a) -/

/-- `z ∈ 𝖳_I` -/
def InSx (X : Idx σ ι G) (I : ι) (z : ∀ a, T a) : Prop := ∀ a, X.sx a ≠ I → z a = 0

/-- `f` induces isomorphisms `H(𝖳_I, D_{II}) → H(𝖳'_I, D'_{II})` for all `I`, written with
representatives.  (`X.diag f` maps `𝖳_I` to `𝖳'_I` by `f_{II}`, and so on.) -/
structure DiagIso (X : Idx σ ι G) (D : Module.End 𝕜 (∀ a, T a)) (D' : Module.End 𝕜 (∀ a, T' a))
    (f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)) : Prop where
  inj : ∀ (I : ι) (z : ∀ a, T a), InSx X I z → X.diag D z = 0 →
    (∃ w' : ∀ a, T' a, InSx X I w' ∧ X.diag f z = X.diag D' w') →
    ∃ w : ∀ a, T a, InSx X I w ∧ z = X.diag D w
  surj : ∀ (I : ι) (z' : ∀ a, T' a), InSx X I z' → X.diag D' z' = 0 →
    ∃ z : ∀ a, T a, InSx X I z ∧ X.diag D z = 0 ∧
      ∃ w' : ∀ a, T' a, InSx X I w' ∧ z' = X.diag f z + X.diag D' w'

open Classical in
/-- the component of `z` in `𝖳_I` -/
noncomputable def trunc (X : Idx σ ι G) (I : ι) (z : ∀ a, T a) : ∀ a, T a :=
  fun a => if X.sx a = I then z a else 0

theorem inSx_trunc (I : ι) (z : ∀ a, T a) : InSx X I (trunc X I z) := by
  classical
  intro a ha; simp [trunc, ha]

theorem Idx.Dia.trunc {n : G} {f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)} (h : X.Dia n f) (I : ι)
    (z : ∀ a, T a) : f (trunc X I z) = LeanCore.trunc X I (f z) := by
  classical
  funext b
  rw [LeanCore.trunc, apply_eq_sum, apply_eq_sum]
  split_ifs with hb
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h0 : cmp f b a = 0
    · simp [h0]
    · rw [LeanCore.trunc, ite_eq_left ((h a b h0).1.trans hb)]
  · refine Finset.sum_eq_zero fun a _ => ?_
    by_cases h0 : cmp f b a = 0
    · simp [h0]
    · rw [LeanCore.trunc, ite_eq_right (fun h1 => hb ((h a b h0).1.symm.trans h1)), map_zero]

theorem sum_trunc [DecidableEq ι] (z : ∀ a, T a) :
    ∑ I ∈ Finset.univ.image X.sx, trunc X I z = z := by
  classical
  funext a
  rw [Finset.sum_apply, Finset.sum_eq_single (X.sx a)]
  · simp [trunc]
  · intro I _ hI; simp [trunc, Ne.symm hI]
  · intro h; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ a)) h

theorem DiagIso.inj_total {D : Module.End 𝕜 (∀ a, T a)} {D' : Module.End 𝕜 (∀ a, T' a)}
    {f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)} (hD : X.Loc 1 D) (hD' : X.Loc 1 D') (hf : X.Loc 0 f)
    (h : DiagIso X D D' f) (z : ∀ a, T a) (hz : X.diag D z = 0) (w' : ∀ a, T' a)
    (hw : X.diag f z = X.diag D' w') : ∃ w, z = X.diag D w := by
  classical
  have H : ∀ I, ∃ w : ∀ a, T a, trunc X I z = X.diag D w := by
    intro I
    obtain ⟨w, _, hw1⟩ := h.inj I (trunc X I z) (inSx_trunc I z)
      (by rw [hD.diag.trunc, hz]; funext a; simp [trunc])
      ⟨trunc X I w', inSx_trunc I w', by rw [hf.diag.trunc, hD'.diag.trunc, hw]⟩
    exact ⟨w, hw1⟩
  choose w hw1 using H
  refine ⟨∑ I ∈ Finset.univ.image X.sx, w I, ?_⟩
  rw [map_sum, ← Finset.sum_congr rfl fun I _ => hw1 I, sum_trunc]

theorem DiagIso.surj_total {D : Module.End 𝕜 (∀ a, T a)} {D' : Module.End 𝕜 (∀ a, T' a)}
    {f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)} (hD' : X.Loc 1 D')
    (h : DiagIso X D D' f) (z' : ∀ a, T' a) (hz : X.diag D' z' = 0) :
    ∃ z, X.diag D z = 0 ∧ ∃ w', z' = X.diag f z + X.diag D' w' := by
  classical
  have H : ∀ I, ∃ z : ∀ a, T a, X.diag D z = 0 ∧
      ∃ w', trunc X I z' = X.diag f z + X.diag D' w' := by
    intro I
    obtain ⟨z, _, h1, w', _, h2⟩ := h.surj I (trunc X I z') (inSx_trunc I z')
      (by rw [hD'.diag.trunc, hz]; funext a; simp [trunc])
    exact ⟨z, h1, w', h2⟩
  choose z h1 w' h2 using H
  refine ⟨∑ I ∈ Finset.univ.image X.sx, z I, ?_, ∑ I ∈ Finset.univ.image X.sx, w' I, ?_⟩
  · rw [map_sum]; exact Finset.sum_eq_zero fun I _ => h1 I
  · rw [map_sum, map_sum, ← Finset.sum_add_distrib, ← Finset.sum_congr rfl fun I _ => h2 I,
      sum_trunc]

/-- **Lemma 15.3 (a).** A local chain map which induces isomorphisms on the cohomology of all diagonal
parts has a local homotopy inverse. -/
theorem localHtpyInverse (hinj : ∀ a b, X.sx a = X.sx b → X.deg a = X.deg b → a = b)
    {D : Module.End 𝕜 (∀ a, T a)} {D' : Module.End 𝕜 (∀ a, T' a)}
    (hD : X.Loc 1 D) (hDD : D * D = 0) (hD' : X.Loc 1 D') (hDD' : D' * D' = 0)
    {f : (∀ a, T a) →ₗ[𝕜] (∀ a, T' a)} (hf : X.Loc 0 f) (hfD : ∀ z, f (D z) = D' (f z))
    (h : DiagIso X D D' f) : ∃ g, LocalHtpyEquiv X D D' f g := by
  obtain ⟨E, DE, P, J, K, _, _, hc, hs, lP, lJ, lK, dJ, cE, hE⟩ := exists_minimal_model hinj hD hDD
  obtain ⟨E', DE', P', J', K', sDE', _, hc', hs', lP', lJ', lK', dJ', cE', hE'⟩ :=
    exists_minimal_model hinj hD' hDD'
  -- `φ = P' f J` is bijective on the diagonal
  have lφ : X.Loc 0 (P' ∘ₗ f ∘ₗ J) := lP'.comp' (hf.comp' lJ (l := 0) (by norm_num)) (by norm_num)
  set φ₀ := X.diag (P' ∘ₗ f ∘ₗ J) with hφ₀
  have eφ₀ : φ₀ = X.diag P' ∘ₗ X.diag f ∘ₗ incl E := by
    rw [hφ₀, Idx.Loc.diag_comp lP' (hf.comp' lJ (l := 0) (by norm_num)), Idx.Loc.diag_comp hf lJ, dJ]
  -- the diagonal parts of the identities for `P'`
  have dP'J' : ∀ e, X.diag P' (incl E' e) = e := by
    intro e
    have h1 : P' ∘ₗ J' = LinearMap.id := LinearMap.ext hs'.pj
    have h2 := Idx.Loc.diag_comp lP' lJ'
    have h3 : X.Dia 0 (LinearMap.id : (∀ a, E' a) →ₗ[𝕜] _) := Idx.Dia.one
    rw [h1, h3.diag_eq, dJ'] at h2
    exact (congrArg (fun g => g e) h2).symm
  have dP'D' : ∀ z, X.diag P' (X.diag D' z) = 0 := by
    intro z
    have h1 : P' ∘ₗ D' = DE' ∘ₗ P' := LinearMap.ext hc'.pD
    have h2 := Idx.Loc.diag_comp lP' hD'
    have h3 : X.Str 1 (DE' ∘ₗ P') := sDE'.comp_loc' lP' (by norm_num)
    rw [h1, h3.diag_eq_zero] at h2
    exact (congrArg (fun g => g z) h2).symm
  have dfD : ∀ z, X.diag f (X.diag D z) = X.diag D' (X.diag f z) := by
    intro z
    have h1 : f ∘ₗ D = D' ∘ₗ f := LinearMap.ext hfD
    have h2 := Idx.Loc.diag_comp hf hD
    rw [h1, Idx.Loc.diag_comp hD' hf] at h2
    exact (congrArg (fun g => g z) h2).symm
  have bij : Function.Bijective φ₀ := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro e he
      rw [eφ₀] at he
      have hcl : X.diag D' (X.diag f (incl E e)) = 0 := by rw [← dfD, cE, map_zero]
      obtain ⟨e', ⟨w, hw⟩, _⟩ := hE' _ hcl
      have : e' = 0 := by
        have h1 := congrArg (X.diag P') hw
        rw [map_add, dP'J', dP'D', add_zero] at h1
        rw [← h1]; exact he
      rw [this, map_zero, zero_add] at hw
      obtain ⟨v, hv⟩ := h.inj_total hD hD' hf (incl E e) (cE e) w hw
      obtain ⟨e₁, _, hu⟩ := hE (incl E e) (cE e)
      rw [hu e ⟨0, by simp⟩, hu 0 ⟨v, by simpa using hv⟩]
    · intro e'
      obtain ⟨z, hz, w', hw'⟩ := h.surj_total hD' (incl E' e') (cE' e')
      obtain ⟨e, ⟨w, hw⟩, _⟩ := hE z hz
      refine ⟨e, ?_⟩
      have h1 := congrArg (X.diag P') hw'
      rw [dP'J', map_add, dP'D', add_zero, hw, map_add, dfD, map_add, dP'D', add_zero] at h1
      rw [eφ₀]; exact h1.symm
  let ψe := LinearEquiv.ofBijective φ₀ bij
  have hψ1 : ψe.symm.toLinearMap ∘ₗ φ₀ = LinearMap.id := LinearMap.ext fun x => ψe.symm_apply_apply x
  have hψ2 : φ₀ ∘ₗ ψe.symm.toLinearMap = LinearMap.id := LinearMap.ext fun x => ψe.apply_symm_apply x
  -- the inverse of a homogeneous bijection is homogeneous
  have dψ : X.Dia 0 ψe.symm.toLinearMap := by
    classical
    have dφ₀ : X.Dia 0 φ₀ := lφ.diag
    let r : σ → σ → Prop := fun a b => X.sx a = X.sx b ∧ X.deg b = X.deg a + 0
    have hr : X.Dia 0 (part r ψe.symm.toLinearMap) := by
      intro a b hb
      rw [cmp_part] at hb
      split_ifs at hb with h1
      · exact h1
      · exact (hb rfl).elim
    have e : part r ψe.symm.toLinearMap ∘ₗ φ₀ = LinearMap.id := by
      apply ext_cmp
      intro c a
      have e1 : cmp (LinearMap.id : (∀ a, E a) →ₗ[𝕜] _) c a
          = ∑ b, cmp ψe.symm.toLinearMap c b ∘ₗ cmp φ₀ b a := by rw [← hψ1, cmp_comp]
      by_cases hca : c = a
      · subst hca
        rw [e1, cmp_comp]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : cmp φ₀ b c = 0
        · rw [hb, LinearMap.comp_zero, LinearMap.comp_zero]
        · have := dφ₀ c b hb
          rw [cmp_part_of ⟨this.1.symm, by linear_combination -this.2⟩]
      · have h0 : cmp (LinearMap.id : (∀ a, E a) →ₗ[𝕜] _) c a = 0 := cmp_one_ne hca
        rw [h0]
        by_contra h1
        have := (hr.comp dφ₀) a c h1
        exact hca (hinj c a this.1.symm (by linear_combination this.2))
    have : part r ψe.symm.toLinearMap = ψe.symm.toLinearMap := by
      calc part r ψe.symm.toLinearMap
          = part r ψe.symm.toLinearMap ∘ₗ (φ₀ ∘ₗ ψe.symm.toLinearMap) := by
            rw [hψ2, LinearMap.comp_id]
        _ = _ := by rw [← LinearMap.comp_assoc, e, LinearMap.id_comp]
    rw [← this]; exact hr
  obtain ⟨ψ, lψ, hψφ, hφψ⟩ := local_inverse_of_diag lφ dψ.loc hψ1 hψ2
  have a1 : ∀ e, ψ (P' (f (J e))) = e := fun e => congrArg (fun g => g e) hψφ
  have a2 : ∀ e, P' (f (J (ψ e))) = e := fun e => congrArg (fun g => g e) hφψ
  have cφ : ∀ e, P' (f (J (DE e))) = DE' (P' (f (J e))) := fun e => by
    rw [← hc.Dj, hfD, hc'.pD]
  have cψ : ∀ e, ψ (DE' e) = DE (ψ e) := fun e => by
    have := cφ (ψ e)
    rw [a2] at this
    rw [← this, a1]
  -- the homotopy inverse is `g = J ψ P'`
  have cg : ∀ z, J (ψ (P' (D' z))) = D (J (ψ (P' z))) := fun z => by
    rw [hc'.pD, cψ, ← hc.Dj]
  refine ⟨J ∘ₗ ψ ∘ₗ P', hf, lJ.comp' (lψ.comp' lP' (l := 0) (by norm_num)) (by norm_num), hfD,
    cg, ⟨K - (J ∘ₗ ψ ∘ₗ P') ∘ₗ f ∘ₗ K, ?_, fun z => ?_⟩,
    ⟨K' - K' ∘ₗ f ∘ₗ (J ∘ₗ ψ ∘ₗ P'), ?_, fun z => ?_⟩⟩
  · have l1 : X.Loc 0 (J ∘ₗ ψ ∘ₗ P') := lJ.comp' (lψ.comp' lP' (l := 0) (by norm_num)) (by norm_num)
    exact lK.sub (l1.comp' (hf.comp' lK (l := -1) (by norm_num)) (by norm_num))
  · -- `g f = J P + g f (D K + K D)`
    have h1 := hc.htpy z
    have h2 := congrArg (fun y => J (ψ (P' (f y)))) h1
    simp only [map_sub, map_add, a1, hfD, cg] at h2
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
    calc z - J (ψ (P' (f z)))
        = (z - J (P z)) - (J (ψ (P' (f z))) - J (P z)) := by abel
      _ = _ := by rw [h1, h2]; abel
  · have l1 : X.Loc 0 (J ∘ₗ ψ ∘ₗ P') := lJ.comp' (lψ.comp' lP' (l := 0) (by norm_num)) (by norm_num)
    exact lK'.sub (lK'.comp' (hf.comp' l1 (l := 0) (by norm_num)) (by norm_num))
  · have h1 := hc'.htpy z
    have h2 := hc'.htpy (f (J (ψ (P' z))))
    rw [a2, ← hfD, ← cg] at h2
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
    calc z - f (J (ψ (P' z)))
        = (z - J' (P' z)) - (f (J (ψ (P' z))) - J' (P' z)) := by abel
      _ = _ := by rw [h1, h2]; abel

end LeanCore
