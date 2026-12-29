-- Context (true and complete): mathematics, homological algebra and algebraic geometry of projective space, from a study of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesSerre.Monomial

/-!
# The cohomology of the line bundles in the quotient category

`O(b) = quot (S(b))`, the image of the free graded module `S(b)` in `QMod R N`.

* `quot_map_res_bijective`: `Hom(M, res Y) → Hom(quot M, quot (res Y))` is bijective, for a module `Y` over a chart;
* `ext_res_eq_zero`: `Ext^n(quot P, quot (res Y)) = 0` for `n ≥ 1` and `P` projective;
* `chain`: the induction along the exact sequences `0 → H_j → M_j → H_(j+1) → 0`, that ends with the torsion module `H_N`;
* `quot_line_bijective`: `Hom(S(a), S(b)) → Hom(O(a), O(b))` is bijective if `b - a > -N`, or if `N ≥ 2`;
* `quot_line_ext`: `Ext^n(O(a), O(b)) = 0` for `n ≥ 1`, except for `n = N - 1` and `b - a ≤ -N`.
-/

universe w u

open CategoryTheory Limits Opposite Abelian

namespace ThimblesSerre

variable {R : Type u} [CommRing R] {N : ℕ}

lemma res_isLocal {I : Set (Fin N)} (hI : I.Nonempty) (Y : GrMod R N I) {M M' : GrMod R N ∅} (s : M ⟶ M')
    (hs : (Tors R N).isoModSerre s) : Function.Bijective fun f : M' ⟶ (res R I).obj Y => s ≫ f := by
  have h1 : IsIso ((loc R I).map s) := loc_inverts R I hI s hs
  have h2 : (fun f : M' ⟶ (res R I).obj Y => s ≫ f) = (locAdj R I).homEquiv M Y ∘ (fun g => (loc R I).map s ≫ g) ∘
      ((locAdj R I).homEquiv M' Y).symm := by
    funext f
    refine ((locAdj R I).homEquiv M Y).symm.injective ?_
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact Adjunction.homEquiv_naturality_left_symm _ _ _
  rw [h2]
  refine (Equiv.bijective _).comp (Function.Bijective.comp ⟨fun f g h => (cancel_epi _).mp h, fun g =>
    ⟨inv ((loc R I).map s) ≫ g, IsIso.hom_inv_id_assoc _ _⟩⟩ (Equiv.bijective _))

/-- **The modules over a chart are local objects** for the quotient functor. -/
theorem quot_map_res_bijective {I : Set (Fin N)} (hI : I.Nonempty) (Y : GrMod R N I) (M : GrMod R N ∅) :
    Function.Bijective fun f : M ⟶ (res R I).obj Y => (quot R N).map f := by
  constructor
  · intro f g h
    obtain ⟨X, s, hs, h1⟩ := (MorphismProperty.map_eq_iff_precomp (quot R N) (Tors R N).isoModSerre f g).mp h
    exact (res_isLocal hI Y s hs).1 h1
  · intro φ
    obtain ⟨ψ, hψ⟩ := Localization.exists_rightFraction (quot R N) (Tors R N).isoModSerre φ
    obtain ⟨g, hg⟩ := (res_isLocal hI Y ψ.s ψ.hs).2 ψ.f
    have h1 : IsIso ((quot R N).map ψ.s) := Localization.inverts (quot R N) (Tors R N).isoModSerre ψ.s ψ.hs
    refine ⟨g, ?_⟩
    change (quot R N).map g = φ
    rw [hψ, ← cancel_epi ((quot R N).map ψ.s), MorphismProperty.RightFraction.map_s_comp_map, ← Functor.map_comp]
    exact congrArg _ hg

/-- **The modules over a chart have no higher cohomology.** -/
theorem ext_res_eq_zero [HasExt.{w} (QMod R N)] {I : Set (Fin N)} (hI : I.Nonempty) (Y : GrMod R N I) (P : GrMod R N ∅)
    [Projective P] {n : ℕ} (hn : n ≠ 0) (α : Ext ((quot R N).obj P) ((quot R N).obj ((res R I).obj Y)) n) : α = 0 := by
  let : HasExt (GrMod R N I) := HasExt.standard _
  have h1 : Projective ((loc R I).obj P) := (locAdj R I).map_projective P inferInstance
  have h2 : Projective ((chart R I hI).obj ((quot R N).obj P)) := h1.of_iso ((chartIso R I hI).app P).symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨β, rfl⟩ := ((chartAdj R I hI).extEquiv (X := (quot R N).obj P) (Y := Y) (n := m + 1)).surjective α
  rw [Ext.eq_zero_of_projective β, map_zero]

section
variable (R)

/-- The exact sequence `0 → H_j → M_j → H_(j+1) → 0` in the quotient category. -/
lemma quot_chain (j : Fin N) (b : ℤ) :
    ((ShortComplex.mk (inM R j b) (outM R j b) (inM_outM j b)).map (quot R N)).ShortExact :=
  (chain_shortExact j b).map_of_exact _

/-- `H_N` is `0` in the quotient category. -/
lemma quot_last (b : ℤ) : IsZero ((quot R N).obj (modH R N N b)) := (quot_isZero_iff R N _).mpr (tors_last b)

/-- **The induction along the chain**, from `H_N` to `H_0`. -/
theorem chain [HasExt.{w} (QMod R N)] (a b : ℤ) (i : ℕ) : ∀ j : ℕ, j + i = N →
    ((j = N → -(N : ℤ) < b - a) → Function.Injective fun f : modH R N 0 a ⟶ modH R N j b => (quot R N).map f) ∧
    ((j + 1 = N → -(N : ℤ) < b - a) → Function.Surjective fun f : modH R N 0 a ⟶ modH R N j b => (quot R N).map f) ∧
    (∀ n : ℕ, n ≠ 0 → (n + j + 1 = N → -(N : ℤ) < b - a) →
      ∀ α : Ext ((quot R N).obj (modH R N 0 a)) ((quot R N).obj (modH R N j b)) n, α = 0) := by
  induction i with
  | zero =>
    intro j hj
    obtain rfl : j = N := hj
    refine ⟨fun h f g _ => ?_, fun _ φ => ⟨0, (quot_last R b).eq_of_tgt _ _⟩, fun n _ _ α => ?_⟩
    · refine hom_ext_one ?_
      rw [last_eq_zero b (h rfl) (f.app _ (one R j a)), last_eq_zero b (h rfl) (g.app _ (one R j a))]
    · exact (Ext.comp_mk₀_id α).symm.trans (by rw [(quot_last R b).eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.comp_zero])
  | succ i ih =>
    intro j hj
    have hjN : j < N := by omega
    obtain ⟨ih1, ih2, ih3⟩ := ih (j + 1) (by omega)
    have hS := quot_chain R (⟨j, hjN⟩ : Fin N) b
    have hM := quot_map_res_bijective (R := R) (Set.singleton_nonempty (⟨j, hjN⟩ : Fin N)) (modM R ⟨j, hjN⟩ b)
      (modH R N 0 a)
    have h0 := chain_shortExact (R := R) (⟨j, hjN⟩ : Fin N) b
    have hin : Mono (inM R (⟨j, hjN⟩ : Fin N) b) := h0.mono_f
    have hout : Epi (outM R (⟨j, hjN⟩ : Fin N) b) := h0.epi_g
    have hqin : Mono ((quot R N).map (inM R (⟨j, hjN⟩ : Fin N) b)) := hS.mono_f
    refine ⟨fun _ f g h => ?_, fun hc φ => ?_, fun n hn hc α => ?_⟩
    · rw [← cancel_mono (inM R (⟨j, hjN⟩ : Fin N) b)]
      refine hM.1 ?_
      change (quot R N).map _ = (quot R N).map _
      rw [Functor.map_comp, Functor.map_comp]
      exact congrArg (· ≫ (quot R N).map (inM R (⟨j, hjN⟩ : Fin N) b)) h
    · obtain ⟨f, hf⟩ := hM.2 (φ ≫ (quot R N).map (inM R (⟨j, hjN⟩ : Fin N) b))
      change (quot R N).map f = _ at hf
      have h1 : f ≫ outM R (⟨j, hjN⟩ : Fin N) b = 0 := by
        refine ih1 hc ?_
        change (quot R N).map _ = (quot R N).map _
        rw [Functor.map_comp, hf, Category.assoc, ← Functor.map_comp, inM_outM, Functor.map_zero, comp_zero,
          Functor.map_zero]
      refine ⟨h0.exact.lift f h1, ?_⟩
      change (quot R N).map _ = φ
      rw [← cancel_mono ((quot R N).map (inM R (⟨j, hjN⟩ : Fin N) b)), ← hf, ← Functor.map_comp]
      exact congrArg _ (h0.exact.lift_f f h1)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      obtain ⟨β, rfl⟩ := Ext.covariant_sequence_exact₁ _ hS α
        (ext_res_eq_zero (Set.singleton_nonempty (⟨j, hjN⟩ : Fin N)) (modM R ⟨j, hjN⟩ b) _ hn _) (n₀ := m) rfl
      by_cases hm : m = 0
      · subst hm
        obtain ⟨φ, rfl⟩ := Ext.mk₀_bijective _ _ |>.2 β
        obtain ⟨f, rfl⟩ := ih2 (fun h => hc (by omega)) φ
        have h1 : Projective.factorThru f (outM R (⟨j, hjN⟩ : Fin N) b) ≫ outM R (⟨j, hjN⟩ : Fin N) b = f :=
          Projective.factorThru_comp _ _
        change (Ext.mk₀ ((quot R N).map f)).comp hS.extClass _ = 0
        rw [← h1, Functor.map_comp, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc _ _ _ _ (zero_add 1) (by omega)]
        have h2 := hS.comp_extClass
        refine (congrArg (fun γ => (Ext.mk₀ ((quot R N).map
          (Projective.factorThru f (outM R (⟨j, hjN⟩ : Fin N) b)))).comp γ (zero_add 1)) h2).trans ?_
        exact Ext.comp_zero _ _ _ _ _
      · rw [ih3 m hm (fun h => hc (by omega)) β, Ext.zero_comp]

/-- **`Hom(S(a), S(b)) = Hom(O(a), O(b))`.** -/
theorem quot_line_bijective (a b : ℤ) (h : -(N : ℤ) < b - a) :
    Function.Bijective fun f : modH R N 0 a ⟶ modH R N 0 b => (quot R N).map f := by
  let : HasExt (QMod R N) := HasExt.standard _
  have h1 := chain R a b N 0 (Nat.zero_add N)
  exact ⟨h1.1 fun _ => h, h1.2.1 fun _ => h⟩

/-- **The higher cohomology of the line bundles**: `Ext^n(O(a), O(b)) = 0` for `n ≥ 1`, if `n ≠ N - 1` or `b - a > -N`. -/
theorem quot_line_ext [HasExt.{w} (QMod R N)] (a b : ℤ) (n : ℕ) (hn : n ≠ 0) (h : n + 1 ≠ N ∨ -(N : ℤ) < b - a)
    (α : Ext ((quot R N).obj (modH R N 0 a)) ((quot R N).obj (modH R N 0 b)) n) : α = 0 :=
  (chain R a b N 0 (Nat.zero_add N)).2.2 n hn (fun h1 => h.resolve_left (not_not.mpr h1)) α

end

end ThimblesSerre
