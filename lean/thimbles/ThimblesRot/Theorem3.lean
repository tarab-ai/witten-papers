-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesRot.Products
import ThimblesRot.Step1

/-!
# Theorem 3 of the paper, conditional on the theory of interfaces

`InterfaceTheory` contains what the paper takes from Gaiotto-Moore-Witten (GMW) about branes and interfaces of `T^N`; `Rotation` contains
what it takes about the interface `𝔍^(+-+)`.  Nothing in this file constructs these data: **`theorem_three` is a conditional
theorem.**

What is not assumed, but proved: the category of thimbles (from the complexes `Hop(i, j)`), `Φ^(N+1) = [2]` on the thimbles, the
homotopy type of the Chan-Paton spaces from the reductions modulo primes (Step 1), the classification of the
amplitudes by the numbers `n_e` (Step 3), `n_e = ± 1` (Step 4), and the signs (Step 5).
-/

universe v u w

open CategoryTheory Pretriangulated Limits
open scoped TensorProduct ZeroObject
open Thimbles.Model

namespace Thimbles.Rot

instance factPrimes (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

variable {N : ℕ} {θ : ℝ}

/-- **Input from GMW: branes and interfaces of `T^N`.**  `Br p` is the category of branes with coefficients in `𝔽_p`, with
morphisms up to homotopy.  Interfaces have coefficients in `ℤ`.  `η = ± 1` is the sign convention of the
Maurer-Cartan equation. -/
structure InterfaceTheory (hθ : SmallAngle θ N) (η : ℤˣ) (Br : Nat.Primes → Type u) [∀ p, Category.{v} (Br p)]
    [∀ p, Preadditive (Br p)] [∀ p : Nat.Primes, Linear (ZMod p) (Br p)] [∀ p, HasZeroObject (Br p)]
    [∀ p, HasShift (Br p) ℤ] [∀ p, ∀ n : ℤ, (shiftFunctor (Br p) n).Additive] [∀ p, Pretriangulated (Br p)] where
  /-- the thimbles, with `Hom(T_i, T_j[n]) = Hⁿ(Hop(i, j))`; they generate (GMW, Section 5) -/
  branes : ∀ p : Nat.Primes, ThimbleData (ZMod p) (Br p) hθ
  /-- the interfaces between `T^N` and `T^N` over `ℤ` (GMW, Section 6.1) -/
  Iface : Type w
  /-- homotopy equivalence of interfaces -/
  Eqv : Iface → Iface → Prop
  eqv : Equivalence Eqv
  /-- the identity interface `ℑ𝔡` -/
  one : Iface
  /-- the composition `⊠` (GMW, Section 6.2) -/
  box : Iface → Iface → Iface
  /-- the shift of the degree of the Chan-Paton spaces -/
  sh : Iface → ℤ → Iface
  sh_congr : ∀ J J' n, Eqv J J' → Eqv (sh J n) (sh J' n)
  sh_sh : ∀ J m n, Eqv (sh (sh J m) n) (sh J (m + n))
  sh_zero : ∀ J, Eqv (sh J 0) J
  /-- the functor `B ↦ B ⊠ (J ⊗ 𝔽_p)` on branes: `⊠` is a bifunctor (GMW, Section 6.2) -/
  act : ∀ p, Iface → (Br p ⥤ Br p)
  act_add : ∀ p J, (act p J).Additive
  act_lin : ∀ (p : Nat.Primes) J, (act p J).Linear (ZMod p)
  act_shift : ∀ p J X (n : ℤ), Nonempty ((act p J).obj (X⟦n⟧) ≅ ((act p J).obj X)⟦n⟧)
  act_tri : ∀ p J, ∀ T ∈ distTriang (Br p),
    ∃ h, Triangle.mk ((act p J).map T.mor₁) ((act p J).map T.mor₂) h ∈ distTriang (Br p)
  act_congr : ∀ p J J', Eqv J J' → Nonempty (act p J ≅ act p J')
  act_one : ∀ p, Nonempty (act p one ≅ 𝟭 (Br p))
  act_box : ∀ p J J', Nonempty (act p (box J J') ≅ act p J ⋙ act p J')
  act_sh : ∀ p J (n : ℤ), Nonempty (act p (sh J n) ≅ act p J ⋙ shiftFunctor (Br p) n)
  /-- the Chan-Paton spaces `E(J)_ij`, with the scalar part of the amplitude as differential -/
  cp : Iface → Fin N → Fin N → CochainComplex (ModuleCat.{0} ℤ) ℤ
  cp_free : ∀ J i j n, Module.Free ℤ ((cp J i j).X n)
  cp_finite : ∀ J i j n, Module.Finite ℤ ((cp J i j).X n)
  cp_bounded : ∀ J i j, ∃ d : ℤ, (cp J i j).IsStrictlyLE d
  /-- the cohomology of the Chan-Paton space of a brane at the vacuum `j`, in degree `n`; it depends only on the homotopy
  type of the brane -/
  E : ∀ p, Fin N → ℤ → (Br p ⥤ ModuleCat.{0} ℤ)
  /-- the Chan-Paton space of the thimble `T_i` is `𝔽_p`, in degree `0`, at the vacuum `i` -/
  E_self : ∀ (p : Nat.Primes) i, Nonempty ((E p i 0).obj ((branes p).T i) ≅ ModuleCat.of ℤ (ZMod p))
  E_zero : ∀ p i j n, ¬ (i = j ∧ n = 0) → IsZero ((E p j n).obj ((branes p).T i))
  /-- the Chan-Paton space of `T_i ⊠ J` at `j` is `E(J)_ij` -/
  E_box : ∀ (p : Nat.Primes) J i j n,
    Nonempty ((E p j n).obj ((act p J).obj ((branes p).T i)) ≅ (ModPrimes.red p (cp J i j)).homology n)
  /-- the interface with the Chan-Paton spaces `δ_ij ℤ` and the amplitude `B` -/
  ofAmp : ∀ B : Amp (tN ℤ θ N), IsMC (tN ℤ θ N) η B → Iface
  /-- a morphism between amplitudes is a morphism of interfaces -/
  ofAmp_congr : ∀ B B' hB hB', Equivalent (tN ℤ θ N) B B' → Eqv (ofAmp B hB) (ofAmp B' hB')
  /-- the identity interface, GMW (6.13) -/
  ofAmp_id : Eqv (ofAmp (idAmp ℤ θ N η) (isMC_idAmp ℤ hθ η)) one
  /-- **the cancellation lemma** (GMW, Section 7.10): contractible summands of the Chan-Paton spaces can be removed -/
  cancellation : ∀ J, (∀ i, Nonempty (HomotopyEquiv (cp J i i) ModPrimes.unitCx)) →
    (∀ i j, i ≠ j → Nonempty (Homotopy (𝟙 (cp J i j)) 0)) → ∃ B hB, Eqv J (ofAmp B hB)
  /-- if the amplitude modulo `p` has no component from the vacua at the places `≤ r` to those at the places `> r`, the
  interface is a direct sum `J₁ ⊕ J₂` over `𝔽_p`, and `T_i ⊠ J₂ = 0`, `T_j ⊠ J₁ = 0` for `i` left and `j` right of `r` -/
  split : ∀ (p : Nat.Primes) B hB (r : ℕ),
    (∀ i j h, pos i ≤ r → r < pos j → mapAmp (Int.castRingHom (ZMod p)) hθ B i j h = 0) →
    ∃ (F₁ F₂ : Br p ⥤ Br p) (i₁ : F₁ ⟶ act p (ofAmp B hB)) (p₁ : act p (ofAmp B hB) ⟶ F₁)
      (i₂ : F₂ ⟶ act p (ofAmp B hB)) (p₂ : act p (ofAmp B hB) ⟶ F₂),
      p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 _ ∧ (∀ i, pos i ≤ r → ∀ n : ℤ, IsZero (F₂.obj (((branes p).T i)⟦n⟧))) ∧
      ∀ j, r < pos j → ∀ n : ℤ, IsZero (F₁.obj (((branes p).T j)⟦n⟧))

variable {hθ : SmallAngle θ N} {η : ℤˣ} {Br : Nat.Primes → Type u} [∀ p, Category.{v} (Br p)]
    [∀ p, Preadditive (Br p)] [∀ p : Nat.Primes, Linear (ZMod p) (Br p)] [∀ p, HasZeroObject (Br p)]
    [∀ p, HasShift (Br p) ℤ] [∀ p, ∀ n : ℤ, (shiftFunctor (Br p) n).Additive] [∀ p, Pretriangulated (Br p)]

/-- **Input from GMW: the rotation interface** `I = 𝔍^(+-+)`.  It is invertible up to homotopy, (7.127)-(7.128), and
`T_1 ⊠ I = T_0`, (7.131)-(7.133). -/
structure Rotation (𝓘 : InterfaceTheory.{v, u, w} hθ η Br) (hN : 1 < N) where
  I : 𝓘.Iface
  I' : 𝓘.Iface
  inv_right : 𝓘.Eqv (𝓘.box I I') 𝓘.one
  inv_left : 𝓘.Eqv (𝓘.box I' I) 𝓘.one
  rotates : ∀ p, Nonempty ((𝓘.act p I).obj ((𝓘.branes p).T ⟨1, hN⟩) ≅ (𝓘.branes p).T ⟨0, by omega⟩)

namespace InterfaceTheory

variable (𝓘 : InterfaceTheory.{v, u, w} hθ η Br)

/-- `J^n = J ⊠ (J ⊠ (… ⊠ ℑ𝔡))`. -/
def pow (J : 𝓘.Iface) : ℕ → 𝓘.Iface
  | 0 => 𝓘.one
  | n + 1 => 𝓘.box J (pow J n)

lemma act_pow (p : Nat.Primes) (J : 𝓘.Iface) (n : ℕ) : Nonempty (𝓘.act p (𝓘.pow J n) ≅ fpow (𝓘.act p J) n) := by
  induction n with
  | zero => exact 𝓘.act_one p
  | succ n ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e1⟩ := 𝓘.act_box p J (𝓘.pow J n)
    exact ⟨e1 ≪≫ Functor.isoWhiskerLeft (𝓘.act p J) e⟩

/-- **Step 4 of the paper.**  If `⊠ J(B)` is faithful on branes over `𝔽_p` for all primes `p`, then all `n_e = ± 1`. -/
theorem edge_eq_one (B : Amp (tN ℤ θ N)) (hB : IsMC (tN ℤ θ N) η B)
    (hF : ∀ p, (𝓘.act p (𝓘.ofAmp B hB)).Faithful) (e : Fin (N - 1)) : edge hθ B e = 1 ∨ edge hθ B e = -1 := by
  by_contra hne
  have h1 : (edge hθ B e).natAbs ≠ 1 := by omega
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd h1
  obtain ⟨p', rfl⟩ : ∃ p' : Nat.Primes, (p' : ℕ) = p := ⟨⟨p, hp⟩, rfl⟩
  let f : ℤ →+* ZMod p' := Int.castRingHom (ZMod p')
  -- modulo `p` the amplitude has no component across `e`
  have h2 : edge hθ (mapAmp f hθ B) e = 0 := by
    rw [edge_mapAmp]
    exact (CharP.intCast_eq_zero_iff (ZMod p') p' _).mpr (Int.natCast_dvd.mpr hdvd)
  have h3 : ∀ i j h, pos i ≤ (e : ℕ) → (e : ℕ) < pos j → mapAmp f hθ B i j h = 0 := by
    intro i j h hi hj
    have h4 := fam_eq_zero hθ (isMC_mapAmp f hθ hB) h2 hi hj (pos_lt j)
    rw [fam_pos] at h4
    exact (TensorProduct.lid (ZMod p') (ZMod p')).injective (h4.trans (map_zero _).symm)
  obtain ⟨F₁, F₂, i₁, p₁, i₂, p₂, hid, hF₂, hF₁⟩ := 𝓘.split p' B hB e h3
  -- but there is a morphism `T_i → T_j[n]` for the neighbours `i`, `j`
  let i : Fin N := vacN (e : ℕ) (by omega)
  let j : Fin N := vacN (e + 1 : ℕ) (by omega)
  have hi : pos i = e := pos_vacN _ _
  have hj : pos j = e + 1 := pos_vacN _ _
  obtain ⟨g, hg, _⟩ := (𝓘.branes p').exists_gen (i := i) (j := j) (by rw [hi, hj]; exact Or.inr (Or.inl rfl))
  let n := ThimbleData.deg i j
  let G := 𝓘.act p' (𝓘.ofAmp B hB)
  -- the same morphism `T_i[0] → T_j[n]`
  let g' : ((𝓘.branes p').T i)⟦(0 : ℤ)⟧ ⟶ ((𝓘.branes p').T j)⟦n⟧ := (shiftFunctorZero (Br p') ℤ).hom.app _ ≫ g
  have hg' : g' ≠ 0 := by
    intro h0
    refine hg ((cancel_epi ((shiftFunctorZero (Br p') ℤ).hom.app ((𝓘.branes p').T i))).mp (h0.trans comp_zero.symm))
  have h5 : G.map g' = 0 := by
    have h6 := NatTrans.congr_app hid (((𝓘.branes p').T i)⟦(0 : ℤ)⟧)
    have h7 : p₁.app _ ≫ i₁.app _ + p₂.app _ ≫ i₂.app _ = 𝟙 (G.obj (((𝓘.branes p').T i)⟦(0 : ℤ)⟧)) := h6
    rw [← Category.id_comp (G.map g'), ← h7, Preadditive.add_comp, Category.assoc, Category.assoc,
      ← i₁.naturality g', (hF₁ j (by omega) n).eq_of_tgt (F₁.map g') 0, zero_comp, comp_zero, zero_add,
      (hF₂ i (by omega) 0).eq_of_tgt (p₂.app _) 0, zero_comp]
  have := hF p'
  have : G.Additive := 𝓘.act_add p' _
  exact hg' (G.map_injective (h5.trans (G.map_zero _ _).symm))

/-- **Steps 1 to 5 of the paper.**  An interface `J` with `T_i ⊠ J ≅ T_i` for all thimbles over all `𝔽_p`, and such that `⊠ J` is
faithful, is homotopy equivalent to the identity interface. -/
theorem eqv_one (J : 𝓘.Iface) (h : ∀ p i, Nonempty ((𝓘.act p J).obj ((𝓘.branes p).T i) ≅ (𝓘.branes p).T i))
    (hF : ∀ p, (𝓘.act p J).Faithful) : 𝓘.Eqv J 𝓘.one := by
  have hfree := fun i j n => 𝓘.cp_free J i j n
  have hfin := fun i j n => 𝓘.cp_finite J i j n
  have hred : ∀ (p : Nat.Primes) i j n,
      Nonempty ((ModPrimes.red p (𝓘.cp J i j)).homology n ≅ (𝓘.E p j n).obj ((𝓘.branes p).T i)) := by
    intro p i j n
    obtain ⟨e⟩ := h p i
    obtain ⟨e1⟩ := 𝓘.E_box p J i j n
    exact ⟨e1.symm ≪≫ (𝓘.E p j n).mapIso e⟩
  -- Step 1
  obtain ⟨B, hB, hJB⟩ : ∃ B hB, 𝓘.Eqv J (𝓘.ofAmp B hB) := by
    refine 𝓘.cancellation J (fun i => ?_) fun i j hij => ?_
    · obtain ⟨d, hd⟩ := 𝓘.cp_bounded J i i
      refine ModPrimes.homotopyEquiv_of_mod _ d (fun p hp n hn => ?_) fun p hp => ?_
      · obtain ⟨e⟩ := hred ⟨p, hp⟩ i i n
        exact (𝓘.E_zero ⟨p, hp⟩ i i n fun h' => hn h'.2).of_iso e
      · obtain ⟨e⟩ := hred ⟨p, hp⟩ i i 0
        obtain ⟨e1⟩ := 𝓘.E_self ⟨p, hp⟩ i
        exact ⟨e ≪≫ e1⟩
    · obtain ⟨d, hd⟩ := 𝓘.cp_bounded J i j
      refine ModPrimes.contractible_of_mod _ d fun p hp n => ?_
      obtain ⟨e⟩ := hred ⟨p, hp⟩ i j n
      exact (𝓘.E_zero ⟨p, hp⟩ i j n fun h' => hij h'.1).of_iso e
  -- Steps 2 to 5
  refine 𝓘.eqv.trans hJB (𝓘.eqv.trans (𝓘.ofAmp_congr _ _ hB (isMC_idAmp ℤ hθ η) ?_) 𝓘.ofAmp_id)
  refine equivalent_id hθ hB (𝓘.edge_eq_one B hB fun p => ?_)
  obtain ⟨e⟩ := 𝓘.act_congr p _ _ hJB
  have := hF p
  exact Functor.Faithful.of_iso e

end InterfaceTheory

namespace Rotation

variable {𝓘 : InterfaceTheory.{v, u, w} hθ η Br} {hN : 1 < N} (𝓡 : Rotation 𝓘 hN)

/-- `⊠ I` is an exact autoequivalence of the category of branes. -/
lemma exactAut (p : Nat.Primes) : ExactAut (ZMod p) (𝓘.act p 𝓡.I) := by
  refine ⟨?_, 𝓘.act_add p _, 𝓘.act_lin p _, 𝓘.act_shift p _, 𝓘.act_tri p _⟩
  obtain ⟨e1⟩ := 𝓘.act_box p 𝓡.I 𝓡.I'
  obtain ⟨e2⟩ := 𝓘.act_congr p _ _ 𝓡.inv_right
  obtain ⟨e3⟩ := 𝓘.act_box p 𝓡.I' 𝓡.I
  obtain ⟨e4⟩ := 𝓘.act_congr p _ _ 𝓡.inv_left
  obtain ⟨e5⟩ := 𝓘.act_one p
  exact (CategoryTheory.Equivalence.mk (𝓘.act p 𝓡.I) (𝓘.act p 𝓡.I') (e1.symm ≪≫ e2 ≪≫ e5).symm
    (e3.symm ≪≫ e4 ≪≫ e5)).isEquivalence_functor

/-- **Objects**: `T_i ⊠ I^(N+1) ≅ T_i[2]` for every thimble. -/
theorem objects [∀ (p : Nat.Primes) (n : ℤ), (shiftFunctor (Br p) n).Linear (ZMod p)] (p : Nat.Primes) (i : Fin N) :
    Nonempty ((𝓘.act p (𝓘.pow 𝓡.I (N + 1))).obj ((𝓘.branes p).T i) ≅ ((𝓘.branes p).T i)⟦(2 : ℤ)⟧) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨e⟩ := 𝓘.act_pow p 𝓡.I (N + 1)
  obtain ⟨e1⟩ := (𝓘.branes p).rotation_pow hN (𝓡.exactAut p) (𝓡.rotates p) i
  exact ⟨e.app _ ≪≫ e1⟩

/-- **Theorem 3 of the paper, conditional on `InterfaceTheory` and `Rotation`.**  `(𝔍^(+-+))^(N+1)` is homotopy equivalent to
the identity interface shifted by `2`, for every `N ≥ 2`. -/
theorem theorem_three [∀ (p : Nat.Primes) (n : ℤ), (shiftFunctor (Br p) n).Linear (ZMod p)] :
    𝓘.Eqv (𝓘.pow 𝓡.I (N + 1)) (𝓘.sh 𝓘.one 2) := by
  let J := 𝓘.sh (𝓘.pow 𝓡.I (N + 1)) (-2)
  have h1 : 𝓘.Eqv J 𝓘.one := by
    refine 𝓘.eqv_one J (fun p i => ?_) fun p => ?_
    · obtain ⟨e⟩ := 𝓘.act_sh p (𝓘.pow 𝓡.I (N + 1)) (-2)
      obtain ⟨e1⟩ := 𝓡.objects p i
      exact ⟨e.app _ ≪≫ (shiftFunctor (Br p) (-2 : ℤ)).mapIso e1 ≪≫ shiftShiftNeg _ (2 : ℤ)⟩
    · obtain ⟨e⟩ := 𝓘.act_sh p (𝓘.pow 𝓡.I (N + 1)) (-2)
      obtain ⟨e1⟩ := 𝓘.act_pow p 𝓡.I (N + 1)
      have := ((𝓡.exactAut p).pow (N + 1)).equiv
      have h2 : (fpow (𝓘.act p 𝓡.I) (N + 1) ⋙ shiftFunctor (Br p) (-2 : ℤ)).Faithful := inferInstance
      exact Functor.Faithful.of_iso (Functor.isoWhiskerRight e1.symm (shiftFunctor (Br p) (-2 : ℤ)) ≪≫ e.symm)
  have h2 := 𝓘.sh_congr _ _ 2 h1
  have h3 := 𝓘.sh_sh (𝓘.pow 𝓡.I (N + 1)) (-2) 2
  exact 𝓘.eqv.trans (𝓘.eqv.symm (𝓘.sh_zero _)) (𝓘.eqv.trans (𝓘.eqv.symm h3) h2)

end Rotation

end Thimbles.Rot
