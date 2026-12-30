/-
Context (true and complete): pure mathematics (cochains on a grid of cells, in Lean 4).
Nothing here concerns cryptography or security.

Claim 4.9, the identities. The cochains on the nerve of a grid are compared with the cochains of the
double complex `Setup.cech`, whose simplices are finite subsets of an ordered set `V'`, embedded in
the set of the cells by `ι`.

* `δ_apply_map`: the differential `δ` is the coboundary of the library.
* `Matches D A ι`: the double complex `D` belongs to the grid `A`; `Active`: the simplices of the
  grid on which the cochains of `D` live.
* `kN`, `pN`: the homotopy and the functional on the cochains of the grid.
* `Matches.identity`: `δ k + k δ = 1 - j₁ p₁` on the active simplices.
* `kN_degree`, `pN_eq_zero`, `Matches.pN_j₁`: `k` lowers the dimension by one, `p₁` depends on the
  vertices only, `p₁ j₁ = 1`.
* `Matches.sum_eq`: sums over the simplices.

Difference to the paper: the empty simplex belongs to the double complex, with the whole set `Ω` as
its set. So the operators `R_Ω`, `S_Ω` and `v` of the paper are components of `δ`, `c` and `c₀`; the
functional `p₁` is the value of the homotopy at the empty simplex.
-/
import LeanBridge.Grid

open Set MeasureTheory CechData
open scoped ENNReal Classical

namespace LeanBridge.Grid

open LeanCore BoxComplex FinsetCochain

variable {m : ℕ} {V V' : Type*} [Fintype V] [LinearOrder V] [Fintype V'] [LinearOrder V']
  {A : V → Cell m} {X κ E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [Fintype κ] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

/-! ### Cochains on the nerve and functions on all finite sets -/

/-- A cochain on the nerve as a function on the finite subsets of `V'`, continued by zero. -/
noncomputable def raw (ι : V' ↪o V) (z : (nerve A).S → E) (J : Finset V') : E :=
  if h : J.map ι.toEmbedding ∈ (nerve A).simp then z ⟨_, h⟩ else 0

theorem raw_of_mem {ι : V' ↪o V} (z : (nerve A).S → E) {J : Finset V'}
    (h : J.map ι.toEmbedding ∈ (nerve A).simp) : raw ι z J = z ⟨_, h⟩ := dite_eq_left h

theorem raw_empty (ι : V' ↪o V) (z : (nerve A).S → E) : raw ι z ∅ = 0 :=
  dite_eq_right fun h => by simpa using (nerve A).ne _ h

theorem raw_add (ι : V' ↪o V) (z w : (nerve A).S → E) (J : Finset V') :
    raw ι (z + w) J = raw ι z J + raw ι w J := by
  rw [raw, raw, raw]
  split_ifs
  · rfl
  · exact (add_zero 0).symm

theorem raw_smul (ι : V' ↪o V) (c : ℝ) (z : (nerve A).S → E) (J : Finset V') :
    raw ι (c • z) J = c • raw ι z J := by
  rw [raw, raw]
  split_ifs
  · rfl
  · exact (smul_zero c).symm

theorem sgn_map (ι : V' ↪o V) (b : V') (J : Finset V') :
    sgn (ι b) (J.map ι.toEmbedding) = sgn b J := by
  rw [sgn, sgn, Finset.filter_map, Finset.card_map]
  congr 2
  ext c
  simp

/-- The differential of the cochains is the coboundary of the function on the finite sets. -/
theorem δ_apply_map (ι : V' ↪o V) (z : (nerve A).S → E) {J : Finset V'}
    (h : J.map ι.toEmbedding ∈ (nerve A).simp) :
    δ A E z ⟨_, h⟩ = coboundary (raw ι z) J := by
  have h1 (I : (nerve A).S) : eps I.1 (J.map ι.toEmbedding) =
      ∑ b ∈ J, if I.1 = (J.erase b).map ι.toEmbedding then sgn b J else 0 := by
    have h2 : eps I.1 (J.map ι.toEmbedding) = ∑ a ∈ J.map ι.toEmbedding,
        if I.1 = (J.map ι.toEmbedding).erase a then sgn a (J.map ι.toEmbedding) else 0 := by
      rw [eps, ← Finset.sum_subset (Finset.subset_univ (J.map ι.toEmbedding))]
      · refine Finset.sum_congr rfl fun a ha => ?_
        refine ite_congr (propext ⟨fun h3 => ?_, fun h3 => ?_⟩) (fun _ => rfl) fun _ => rfl
        · rw [← h3.2, Finset.erase_insert h3.1]
        · rw [h3]
          exact ⟨Finset.notMem_erase _ _, Finset.insert_erase ha⟩
      · intro a _ ha
        refine ite_eq_right ?_
        rintro ⟨-, h3⟩
        exact ha (h3 ▸ Finset.mem_insert_self a I.1)
    rw [h2, Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.map_erase]
    exact ite_congr rfl (fun _ => sgn_map ι b J) fun _ => rfl
  have h3 (b : V') : sgn b J • raw ι z (J.erase b) =
      ∑ I : (nerve A).S, (if I.1 = (J.erase b).map ι.toEmbedding then sgn b J else 0) • z I := by
    by_cases h4 : (J.erase b).map ι.toEmbedding ∈ (nerve A).simp
    · rw [raw_of_mem z h4, Finset.sum_eq_single ⟨_, h4⟩, ite_eq_left rfl]
      · intro I _ hI
        rw [ite_eq_right fun h5 => hI (Subtype.ext h5), zero_smul]
      · exact fun h5 => (h5 (Finset.mem_univ _)).elim
    · rw [raw, dite_eq_right h4, smul_zero]
      refine (Finset.sum_eq_zero fun I _ => ?_).symm
      rw [ite_eq_right fun h5 => h4 (by rw [← h5]; exact I.2), zero_smul]
  rw [coboundary, Finset.sum_congr rfl fun b _ => h3 b, Finset.sum_comm]
  change ∑ I : (nerve A).S, eps I.1 (J.map ι.toEmbedding) • z I = _
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h1, Finset.sum_smul]

/-! ### The homotopy -/

/-- The setting in which a double complex `D` belongs to the grid `A`, or to a part of it: the
vertices of `D` are vertices of the grid, with the same simplices and the same sizes. -/
structure Matches (D : Setup X E V' κ) (A : V → Cell m) (ι : V' ↪o V) : Prop where
  simp_iff (J : Finset V') : J.Nonempty → (J.map ι.toEmbedding ∈ (nerve A).simp ↔ D.Simp J)
  s_eq (v : V') : D.A.s v = (A (ι v)).s

/-- The finite set in `V'` which belongs to a simplex. -/
noncomputable def pull (ι : V' ↪o V) (I : (nerve A).S) : Finset V' :=
  I.1.preimage ι ι.injective.injOn

theorem pull_map (ι : V' ↪o V) {J : Finset V'} (h : J.map ι.toEmbedding ∈ (nerve A).simp) :
    pull ι (⟨_, h⟩ : (nerve A).S) = J := by
  ext a
  simp [pull]

/-- The simplices of the grid on which the cochains of the double complex live. -/
def Active (D : Setup X E V' κ) (ι : V' ↪o V) (I : (nerve A).S) : Prop :=
  ∃ J ∈ D.cech.P, J.map ι.toEmbedding = I.1

variable (D : Setup X E V' κ) (ι : V' ↪o V)

/-- The restriction of the cochains of the grid to the double complex. -/
noncomputable def up : ((nerve A).S → E) →ₗ[ℝ] D.cech.Cochains where
  toFun z := ⟨fun J => if J ∈ D.cech.P then raw ι z J else 0, fun J hJ => ite_eq_right hJ⟩
  map_add' z w := by
    refine Subtype.ext (funext fun J => ?_)
    change (if J ∈ D.cech.P then raw ι (z + w) J else 0) =
      (if J ∈ D.cech.P then raw ι z J else 0) + if J ∈ D.cech.P then raw ι w J else 0
    by_cases h : J ∈ D.cech.P
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, raw_add]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, add_zero]
  map_smul' c z := by
    refine Subtype.ext (funext fun J => ?_)
    change (if J ∈ D.cech.P then raw ι (c • z) J else 0) =
      c • if J ∈ D.cech.P then raw ι z J else 0
    by_cases h : J ∈ D.cech.P
    · rw [ite_eq_left h, ite_eq_left h, raw_smul]
    · rw [ite_eq_right h, ite_eq_right h, smul_zero]

variable {D ι} in
theorem up_of_mem (z : (nerve A).S → E) {J : Finset V'} (h : J ∈ D.cech.P) :
    (up D ι z).1 J = raw ι z J := ite_eq_left h

/-- The continuation of the cochains of the double complex by zero. -/
noncomputable def down : D.cech.Cochains →ₗ[ℝ] ((nerve A).S → E) where
  toFun φ I := if (pull ι I).map ι.toEmbedding = I.1 then φ.1 (pull ι I) else 0
  map_add' φ ψ := by
    ext I
    by_cases h : (pull ι I).map ι.toEmbedding = I.1
    · simp only [Pi.add_apply, ite_eq_left h]
      rfl
    · simp only [Pi.add_apply, ite_eq_right h, add_zero]
  map_smul' c φ := by
    ext I
    by_cases h : (pull ι I).map ι.toEmbedding = I.1
    · simp only [Pi.smul_apply, ite_eq_left h]
      rfl
    · simp only [Pi.smul_apply, ite_eq_right h, smul_zero]

variable {D ι} in
theorem down_apply (φ : D.cech.Cochains) {J : Finset V'}
    (h : J.map ι.toEmbedding ∈ (nerve A).simp) : down D ι φ ⟨_, h⟩ = φ.1 J := by
  change (if (pull ι (⟨_, h⟩ : (nerve A).S)).map ι.toEmbedding = _ then _ else (0 : E)) = _
  rw [pull_map, ite_eq_left rfl]

variable {D ι} in
theorem down_of_not_active (φ : D.cech.Cochains) {I : (nerve A).S} (h : ¬Active D ι I) :
    down D ι φ I = 0 := by
  change (if (pull ι I).map ι.toEmbedding = I.1 then φ.1 (pull ι I) else 0) = 0
  by_cases h1 : (pull ι I).map ι.toEmbedding = I.1
  · rw [ite_eq_left h1]
    exact φ.2 _ fun h2 => h ⟨_, h2, h1⟩
  · exact ite_eq_right h1

/-- The homotopy on the cochains of the grid. -/
noncomputable def kN (A : V → Cell m) : Module.End ℝ ((nerve A).S → E) :=
  down D ι ∘ₗ D.cech.hT ∘ₗ up D ι

/-- The functional on the cochains of the grid: the value at the empty simplex. -/
noncomputable def pN (A : V → Cell m) : ((nerve A).S → E) →ₗ[ℝ] E :=
  LinearMap.proj ∅ ∘ₗ D.cech.Cochains.subtype ∘ₗ D.cech.hT ∘ₗ up D ι

variable {D ι}

theorem pN_apply (z : (nerve A).S → E) : pN D ι A z = (D.cech.hT (up D ι z)).1 ∅ := rfl

theorem kN_apply (z : (nerve A).S → E) {J : Finset V'}
    (h : J.map ι.toEmbedding ∈ (nerve A).simp) :
    kN D ι A z ⟨_, h⟩ = (D.cech.hT (up D ι z)).1 J := down_apply _ h

theorem kN_of_not_active (z : (nerve A).S → E) {I : (nerve A).S} (h : ¬Active D ι I) :
    kN D ι A z I = 0 := down_of_not_active _ h

theorem simp_of_mem_P {J : Finset V'} (h : J ∈ D.cech.P) : D.Simp J := by
  obtain ⟨x, hx⟩ := D.cech.nonempty_of_mem J h
  exact Setup.simp_of_mem hx.2

variable (hD : Matches D A ι)
include hD

theorem Matches.mem_nerve {J : Finset V'} (h : J ∈ D.cech.P) (hJ : J.Nonempty) :
    J.map ι.toEmbedding ∈ (nerve A).simp := (hD.simp_iff J hJ).2 (simp_of_mem_P h)

/-- The value of the coboundary of a function on the finite sets which is zero at the empty set
after the correction. -/
theorem Matches.coboundary_hT (z : (nerve A).S → E) {J : Finset V'}
    (h : J.map ι.toEmbedding ∈ (nerve A).simp) : δ A E (kN D ι A z) ⟨_, h⟩ =
      coboundary (D.cech.hT (up D ι z)).1 J - j₁ A E (pN D ι A z) ⟨_, h⟩ := by
  have h0 : J.Nonempty := by simpa using (nerve A).ne _ h
  have hJ := (hD.simp_iff J h0).1 h
  rw [δ_apply_map ι _ h, eq_sub_iff_add_eq]
  have h1 (b : V') (hb : (J.erase b).Nonempty) :
      raw ι (kN D ι A z) (J.erase b) = (D.cech.hT (up D ι z)).1 (J.erase b) := by
    have h2 := (hD.simp_iff _ hb).2 (hJ.mono (Finset.erase_subset b J))
    rw [raw_of_mem _ h2, kN_apply z h2]
  change _ + (if (J.map ι.toEmbedding).card = 1 then _ else _) = _
  rw [Finset.card_map]
  by_cases hc : J.card = 1
  · obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hc
    rw [ite_eq_left hc, coboundary_singleton, coboundary_singleton, raw_empty, zero_add]
    rfl
  · rw [ite_eq_right hc, add_zero]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [h1 b]
    rw [← Finset.card_pos, Finset.card_erase_of_mem hb]
    have := Finset.card_pos.2 h0
    omega

/-- The restriction to the double complex commutes with the differentials, on the cochains which
vanish outside of the active simplices. -/
theorem Matches.up_δ {z : (nerve A).S → E} (hz : ∀ I, ¬Active D ι I → z I = 0) :
    up D ι (δ A E z) = D.cech.δC (up D ι z) := by
  refine Subtype.ext (funext fun J => ?_)
  by_cases hJ : J ∈ D.cech.P
  · rw [up_of_mem _ hJ, δC_apply _ hJ]
    rcases J.eq_empty_or_nonempty with rfl | h0
    · rw [raw_empty, coboundary_empty]
    · have h1 := hD.mem_nerve hJ h0
      rw [raw_of_mem _ h1, δ_apply_map ι z h1]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h2 : J.erase b ∈ D.cech.P
      · rw [up_of_mem _ h2]
      · rw [(up D ι z).2 _ h2, raw]
        split_ifs with h3
        · rw [hz]
          rintro ⟨K, hK, h4⟩
          exact h2 (Finset.map_injective _ h4 ▸ hK)
        · rfl
  · rw [(up D ι (δ A E z)).2 _ hJ, (D.cech.δC (up D ι z)).2 _ hJ]

/-- **The homotopy identity** on the active simplices. -/
theorem Matches.identity {z : (nerve A).S → E} (hz : ∀ I, ¬Active D ι I → z I = 0)
    {I : (nerve A).S} (hI : Active D ι I) :
    δ A E (kN D ι A z) I + kN D ι A (δ A E z) I = z I - j₁ A E (pN D ι A z) I := by
  obtain ⟨I, h⟩ := I
  obtain ⟨J, hJ, rfl⟩ := hI
  rw [hD.coboundary_hT z h, kN_apply _ h, hD.up_δ hz]
  have h1 := congrArg (fun φ : D.cech.Cochains => φ.1 J)
    (LinearMap.congr_fun (δC_hT_add (D := D.cech)) (up D ι z))
  change (D.cech.δC (D.cech.hT (up D ι z))).1 J + (D.cech.hT (D.cech.δC (up D ι z))).1 J =
    (up D ι z).1 J at h1
  rw [δC_apply _ hJ, up_of_mem z hJ, raw_of_mem z h] at h1
  rw [← h1]
  abel

omit hD in
/-- The maps lower the degree by one. -/
theorem kN_degree {I J : (nerve A).S} (h : cmp (kN D ι A) J I ≠ 0) : dim J + 1 = dim I := by
  by_contra h1
  refine h (LinearMap.ext fun x => ?_)
  rw [cmp_apply, LinearMap.zero_apply]
  by_cases hJ : Active D ι J
  swap
  · exact kN_of_not_active _ hJ
  obtain ⟨J, hJ'⟩ := J
  obtain ⟨K, hK, rfl⟩ := hJ
  rw [kN_apply _ hJ']
  refine hT_apply_eq_zero fun L hL => ?_
  by_cases hL' : L ∈ D.cech.P
  swap
  · exact (up D ι _).2 _ hL'
  rw [up_of_mem _ hL', raw]
  split_ifs with h2
  · refine Pi.single_eq_of_ne (fun h3 => h1 ?_) _
    have h4 : 0 < K.card := by simpa using (nerve A).ne _ hJ'
    rw [← h3, dim, dim, Finset.card_map, Finset.card_map, hL]
    omega
  · rfl

omit hD in
theorem pN_eq_zero {z : (nerve A).S → E} (hz : ∀ I, dim I = 0 → z I = 0) : pN D ι A z = 0 := by
  rw [pN_apply]
  refine hT_apply_eq_zero fun L hL => ?_
  by_cases hL' : L ∈ D.cech.P
  swap
  · exact (up D ι _).2 _ hL'
  rw [up_of_mem _ hL', raw]
  split_ifs with h2
  · refine hz _ ?_
    rw [dim, Finset.card_map, hL]
    simp
  · rfl

omit hD in
/-- If there are no constants on the special simplices, the functional is zero. -/
theorem pN_eq_zero_of_not (h : ¬D.E₁) (z : (nerve A).S → E) : pN D ι A z = 0 := by
  rw [pN_apply]
  refine (D.cech.hT (up D ι z)).2 ∅ ?_
  rintro (h1 | h1)
  · exact h h1.2
  · exact h1.1 D.empty_mem

/-- The functional of a constant cochain. -/
theorem Matches.pN_j₁ (h : D.E₁) {z : (nerve A).S → E} {x : E}
    (hz : ∀ I, Active D ι I → z I = j₁ A E x I) : pN D ι A z = x := by
  have h0 : ∅ ∈ D.cech.P := Or.inl ⟨D.empty_mem, h⟩
  let φ : D.cech.Cochains := ⟨fun J => if J = ∅ then x else 0, fun J hJ =>
    ite_eq_right fun h1 => hJ (by rw [h1]; exact h0)⟩
  have hφ (J : Finset V') : φ.1 J = if J = ∅ then x else 0 := rfl
  have h1 : up D ι z = D.cech.δC φ := by
    refine Subtype.ext (funext fun J => ?_)
    by_cases hJ : J ∈ D.cech.P
    swap
    · rw [(up D ι z).2 _ hJ, (D.cech.δC φ).2 _ hJ]
    rw [up_of_mem _ hJ, δC_apply _ hJ]
    rcases J.eq_empty_or_nonempty with rfl | h2
    · rw [raw_empty, coboundary_empty]
    have h3 := hD.mem_nerve hJ h2
    rw [raw_of_mem _ h3, hz _ ⟨J, hJ, rfl⟩]
    change (if (J.map ι.toEmbedding).card = 1 then x else 0) = _
    rw [Finset.card_map]
    by_cases hc : J.card = 1
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hc
      rw [ite_eq_left hc, coboundary_singleton]
      rw [hφ, ite_eq_left rfl]
    · rw [ite_eq_right hc]
      refine (Finset.sum_eq_zero fun b hb => ?_).symm
      rw [hφ, ite_eq_right fun h4 => hc ?_, smul_zero]
      rw [← Finset.insert_erase hb, h4]
      simp
  have h2 := congrArg (fun φ : D.cech.Cochains => φ.1 ∅)
    (LinearMap.congr_fun (δC_hT_add (D := D.cech)) φ)
  change (D.cech.δC (D.cech.hT φ)).1 ∅ + (D.cech.hT (D.cech.δC φ)).1 ∅ = φ.1 ∅ at h2
  rw [δC_apply _ h0, coboundary_empty, zero_add, ← h1] at h2
  rwa [hφ, ite_eq_left rfl] at h2

/-! ### Sums over the simplices -/

theorem Matches.size_eq {J : Finset V'} (h0 : J.Nonempty)
    (h : J.map ι.toEmbedding ∈ (nerve A).simp) :
    size (⟨_, h⟩ : (nerve A).S) = D.size J := by
  rw [Setup.size, dite_eq_left h0, size]
  change (J.map ι.toEmbedding).inf' _ (fun v => (A v).s) = _
  rw [Finset.inf'_map]
  exact Finset.inf'_congr _ rfl fun v _ => (hD.s_eq v).symm

/-- A sum over the simplices of the grid, for a function which vanishes outside of the active
ones. -/
theorem Matches.sum_eq {M : Type*} [AddCommMonoid M] {G : (nerve A).S → M} {G' : Finset V' → M}
    (hG : ∀ I, ¬Active D ι I → G I = 0)
    (hG' : ∀ J, ∀ h : J.map ι.toEmbedding ∈ (nerve A).simp, J ∈ D.cech.P → G ⟨_, h⟩ = G' J) :
    ∑ I, G I = ∑ J with J ∈ D.cech.P ∧ J.Nonempty, G' J := by
  rw [← Finset.sum_filter_of_ne (p := fun I => Active D ι I) fun I _ h => by
    by_contra h1
    exact h (hG I h1)]
  symm
  refine Finset.sum_bij (fun J hJ => ⟨J.map ι.toEmbedding,
    hD.mem_nerve (Finset.mem_filter.1 hJ).2.1 (Finset.mem_filter.1 hJ).2.2⟩) ?_ ?_ ?_ ?_
  · intro J hJ
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, J, (Finset.mem_filter.1 hJ).2.1, rfl⟩
  · intro J _ K _ h
    exact Finset.map_injective _ (Subtype.ext_iff.1 h)
  · rintro ⟨I, hI⟩ h
    obtain ⟨J, hJ, rfl⟩ := (Finset.mem_filter.1 h).2
    exact ⟨J, Finset.mem_filter.2 ⟨Finset.mem_univ J, hJ, by simpa using (nerve A).ne _ hI⟩, rfl⟩
  · intro J hJ
    exact (hG' J _ (Finset.mem_filter.1 hJ).2.1).symm

end LeanBridge.Grid
