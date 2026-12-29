-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesRot.LineFans

/-!
# The complexes of an interface with the Chan-Paton spaces of the identity
(Gaiotto-Moore-Witten, Section 6.1)

An interface fan from `(i, i)` to `(j, j)` is a pair of a fan `J⁺ = {i, …, j}` of the positive half-plane and
a fan `J⁻ = {j, …, i}` of the negative half-plane, GMW (6.3)-(6.4).  With Chan-Paton spaces `δ_ij ℤ` the
morphisms of interfaces (6.8) from `(i, i)` to `(j, j)` are

  `C_ij = ⊕_(J⁺, J⁻) R_(J⁺) ⊗ R_(J⁻) = Hop⁺(i, j) ⊗ Hop⁻(j, i)`.

* `IfaceTerm T i j p`: the part of degree `p`; `ifaceD`: the differential `d ⊗ 1 ± 1 ⊗ d`.
* `IfaceN R hθ i j`: this complex for `T^N`.
* `hopCubeM`, `ifaceCube`: `Hop⁻(i, j)` and `C_ij` are cubes with signs.
-/

universe u

open scoped TensorProduct
open CategoryTheory Thimbles.Model

namespace Thimbles.Rot

variable {R : Type u} [CommRing R] {N : ℕ} {θ : ℝ}

/-! ### `d ∘ d = 0` from signs -/

lemma sum_anti {k : ℕ} {T : Finset (Fin k)} (ε : Finset (Fin k) → Fin k → ℤˣ)
    (hε : ∀ S ⊆ T, ∀ m ∈ S, ∀ l ∈ S, m ≠ l →
      ε S m * ε (S.erase m) l = -(ε S l * ε (S.erase l) m))
    (v : Finset (Fin k) → R) {S : Finset (Fin k)} (hS : S ⊆ T) :
    ∑ m ∈ S, ε S m • ∑ l ∈ S.erase m, ε (S.erase m) l • v ((S.erase m).erase l) = 0 := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨m, l⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    simp only
    rw [hε S hS m hx.1 l hx.2.2 hx.2.1.symm, Finset.erase_right_comm, Units.neg_smul, neg_add_cancel]
  · rintro ⟨m, l⟩ hx _ h
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    simp only [Sigma.mk.injEq] at h
    exact hx.2.1 h.1
  · rintro ⟨m, l⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx ⊢
    exact ⟨hx.2.2, hx.2.1.symm, hx.1⟩
  · rintro ⟨m, l⟩ _
    rfl

lemma ext_of {k : ℕ} {T : Finset (Fin k)} {r : ℤ} (v : Sub T r → R) {S : Finset (Fin k)}
    (h : S ⊆ T ∧ (S.card : ℤ) = r) : ext v S = v ⟨S, h⟩ := dite_eq_left h

/-! ### One half-plane -/

section hop
variable {T : Theory R (Fin N)} (L : LineData T) {i j : Fin N}

/-- The fans from `i` to `j` are the subsets of the vacua between them. -/
noncomputable def LineData.fanSub (hij : L.f i < L.f j) {p r : ℤ} (h : r + T.deg i j = p) :
    T.FanIdx i j p ≃ Sub (L.between i j) r where
  toFun t := ⟨inner t.1, L.inner_sub t.2.1 t.2.2.1, by
    have h1 := L.pathDeg_eq hij t.2.1 t.2.2.1
    have h2 := t.2.2.2
    omega⟩
  invFun S := ⟨L.fanList j S.1, L.isFan_fanList hij S.2.1, L.last_fanList _, by
    have h1 := L.pathDeg_eq hij (L.isFan_fanList hij S.2.1) (L.last_fanList _)
    have h2 := S.2.2
    rw [L.inner_fanList] at h1
    omega⟩
  left_inv t := Subtype.ext (L.fanList_inner hij t.2.1 t.2.2.1)
  right_inv S := Subtype.ext (L.inner_fanList S.1)

/-- The coordinates of `Hop(i, j)`. -/
noncomputable def LineData.hopCoord (hij : L.f i < L.f j) {p r : ℤ} (h : r + T.deg i j = p) :
    T.HopTerm i j p ≃ₗ[R] (Sub (L.between i j) r → R) :=
  (LinearEquiv.piCongrRight fun t : T.FanIdx i j p => L.P i t.1).trans
    (LinearEquiv.funCongrLeft R R (L.fanSub hij h).symm)

lemma LineData.ext_hopCoord (hij : L.f i < L.f j) {p r : ℤ} (h : r + T.deg i j = p)
    (x : T.HopTerm i j p) (t : T.FanIdx i j p) :
    ext (L.hopCoord hij h x) (inner t.1) = L.P i t.1 (x t) := by
  refine (ext_apply (L.hopCoord hij h x) (L.fanSub hij h t)).trans ?_
  have h1 : ∀ u : T.FanIdx i j p, u = t → L.P i u.1 (x u) = L.P i t.1 (x t) := by rintro u rfl; rfl
  exact h1 _ ((L.fanSub hij h).symm_apply_apply t)

/-- The differential of `Hop(i, j)` in coordinates. -/
lemma LineData.hop_coord (hij : L.f i < L.f j) {p r : ℤ} (h : r + T.deg i j = p)
    (h' : r + 1 + T.deg i j = p + 1) (x : T.HopTerm i j p) (S : Sub (L.between i j) (r + 1)) :
    L.hopCoord hij h' (T.hopD i j p (p + 1) rfl x) S =
      ∑ m ∈ S.1, L.sign i j S.1 m • ext (L.hopCoord hij h x) (S.1.erase m) := by
  let t := (L.fanSub hij h').symm S
  have ht : inner t.1 = S.1 := congrArg Subtype.val ((L.fanSub hij h').apply_symm_apply S)
  change L.P i t.1 (T.hopD i j p (p + 1) rfl x t) = _
  rw [Theory.hopD, LinearMap.pi_apply, LinearMap.sum_apply, map_sum]
  have h1 : ∀ n : Fin (t.1.length - 1), L.P i t.1 ((T.split i t.1 n (by omega) ∘ₗ
      LinearMap.proj (t.erase rfl n (by omega))) x) =
      sgn T.deg L.D.s i t.1 n • ext (L.hopCoord hij h x) (S.1.erase (t.1[(n : ℕ)]'(by omega))) := by
    intro n
    refine (L.P_split t.2.1 (by omega) _).trans (congrArg _ ?_)
    rw [← ht, ← inner_eraseIdx (L.dropLast_nodup t.2.1) (by omega)]
    exact (L.ext_hopCoord hij h x (t.erase rfl n (by omega))).symm
  rw [Finset.sum_congr rfl fun n _ => h1 n, sum_places (L.dropLast_nodup t.2.1)
    (fun n m => sgn T.deg L.D.s i t.1 n • ext (L.hopCoord hij h x) (S.1.erase m)), ht]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← ht, L.sign_eq hij t.2.1 t.2.2.1]

/-- **`Hop(i, j)` is a cube with signs.** -/
noncomputable def LineData.hopCube (hT : T.SquareZero) (hij : L.f i < L.f j) :
    SignCube (T.Hop hT i j) (L.between i j) (T.deg i j) where
  ε := L.sign i j
  φ p r h := L.hopCoord hij h
  d_coord p r h h' x S := by
    rw [T.Hop_d hT i j p]
    exact L.hop_coord hij h h' x S

end hop

/-! ### Both half-planes -/

section iface
variable (T : Theory R (Fin N))

/-- The interface fans from `(i, i)` to `(j, j)` with `R_J` of degree `p`. -/
noncomputable abbrev IfaceIdx (i j : Fin N) (p : ℤ) : Type :=
  {x : List (Fin N) × List (Fin N) // (IsFan T.z i x.1 ∧ last i x.1 = j) ∧
    (IsNegFan T.z j x.2 ∧ last j x.2 = i) ∧ T.pathDeg i x.1 + T.neg.pathDeg j x.2 = p}

/-- **`C_ij` in degree `p`**: the sum of the `R_(J⁺) ⊗ R_(J⁻)`. -/
abbrev IfaceTerm (i j : Fin N) (p : ℤ) : Type u :=
  (x : IfaceIdx T i j p) → T.path i x.1.1 ⊗[R] T.neg.path j x.1.2

variable {T} {i j : Fin N}

lemma IsNegFan.eraseIdx {z : Fin N → ℂ} {t : List (Fin N)} (h : IsNegFan z i t) {n : ℕ}
    (hn : n + 1 < t.length) : IsNegFan z i (t.eraseIdx n) :=
  isNegFan_iff.mpr ((isNegFan_iff.mp h).eraseIdx hn)

/-- Remove an interior vacuum of the positive fan. -/
noncomputable abbrev IfaceIdx.eraseL {p q : ℤ} (hpq : p + 1 = q) (x : IfaceIdx T i j q) (n : ℕ)
    (hn : n + 1 < x.1.1.length) : IfaceIdx T i j p :=
  ⟨(x.1.1.eraseIdx n, x.1.2), ⟨x.2.1.1.eraseIdx hn, (last_eraseIdx i _ hn).trans x.2.1.2⟩, x.2.2.1, by
    have := T.pathDeg_eraseIdx i x.1.1 x.2.1.1 hn
    have := x.2.2.2
    simp only; omega⟩

/-- Remove an interior vacuum of the negative fan. -/
noncomputable abbrev IfaceIdx.eraseR {p q : ℤ} (hpq : p + 1 = q) (x : IfaceIdx T i j q) (n : ℕ)
    (hn : n + 1 < x.1.2.length) : IfaceIdx T i j p :=
  ⟨(x.1.1, x.1.2.eraseIdx n), x.2.1,
    ⟨IsNegFan.eraseIdx x.2.2.1.1 hn, (last_eraseIdx j _ hn).trans x.2.2.1.2⟩, by
    have := T.neg.pathDeg_eraseIdx j x.1.2 (isNegFan_iff.mp x.2.2.1.1) hn
    have := x.2.2.2
    simp only; omega⟩

variable (T) in
/-- **The differential of `C_ij`**: `d ⊗ 1 + (-1)^(deg R_(J⁺)) 1 ⊗ d`, with the differentials of the two
vacuum categories. -/
noncomputable def ifaceD (i j : Fin N) (p q : ℤ) (hpq : p + 1 = q) :
    IfaceTerm T i j p →ₗ[R] IfaceTerm T i j q :=
  LinearMap.pi fun x =>
    (∑ n : Fin (x.1.1.length - 1), (T.split i x.1.1 n (by omega)).rTensor (T.neg.path j x.1.2) ∘ₗ
      LinearMap.proj (x.eraseL hpq n (by omega))) +
    (T.pathDeg i x.1.1).negOnePow •
      ∑ n : Fin (x.1.2.length - 1), (T.neg.split j x.1.2 n (by omega)).lTensor (T.path i x.1.1) ∘ₗ
        LinearMap.proj (x.eraseR hpq n (by omega))

variable (L : LineData T) (L' : LineData T.neg) (hij : L.f i < L.f j) (hji : L'.f j < L'.f i)
  (hdeg : T.deg i j + T.deg j i = 1) (hdis : Disjoint (L.between i j) (L'.between j i))

/-- The vacua that can stand between `i` and `j` on one of the two sides. -/
noncomputable def middle (i j : Fin N) : Finset (Fin N) := L.between i j ∪ L'.between j i

include hdis in
lemma inter_left {A B : Finset (Fin N)} (hA : A ⊆ L.between i j) (hB : B ⊆ L'.between j i) :
    (A ∪ B) ∩ L.between i j = A := by
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA,
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hB hdis.symm), Finset.union_empty]

include hdis in
lemma inter_right {A B : Finset (Fin N)} (hA : A ⊆ L.between i j) (hB : B ⊆ L'.between j i) :
    (A ∪ B) ∩ L'.between j i = B := by
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hB,
    Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hA hdis), Finset.empty_union]

include hij hji hdeg hdis in
lemma iface_deg {t s : List (Fin N)} (h1 : IsFan T.z i t) (h2 : last i t = j) (h3 : IsNegFan T.z j s)
    (h4 : last j s = i) : T.pathDeg i t + T.neg.pathDeg j s = (inner t ∪ inner s).card + 1 := by
  have h3' := isNegFan_iff.mp h3
  rw [L.pathDeg_eq hij h1 h2, L'.pathDeg_eq hji h3' h4, Finset.card_union_of_disjoint
    (Finset.disjoint_of_subset_left (L.inner_sub h1 h2)
      (Finset.disjoint_of_subset_right (L'.inner_sub h3' h4) hdis)), ← hdeg]
  have : T.neg.deg j i = T.deg j i := rfl
  rw [this]
  push_cast; ring

/-- The interface fans are the subsets of the vacua between `i` and `j`. -/
noncomputable def ifaceSub {p r : ℤ} (h : r + 1 = p) : IfaceIdx T i j p ≃ Sub (middle L L' i j) r where
  toFun x := ⟨inner x.1.1 ∪ inner x.1.2,
    Finset.union_subset_union (L.inner_sub x.2.1.1 x.2.1.2)
      (L'.inner_sub (isNegFan_iff.mp x.2.2.1.1) x.2.2.1.2), by
    have h1 := iface_deg L L' hij hji hdeg hdis x.2.1.1 x.2.1.2 x.2.2.1.1 x.2.2.1.2
    have h2 := x.2.2.2
    omega⟩
  invFun S := ⟨(L.fanList j (S.1 ∩ L.between i j), L'.fanList i (S.1 ∩ L'.between j i)),
    ⟨L.isFan_fanList hij Finset.inter_subset_right, L.last_fanList _⟩,
    ⟨isNegFan_iff.mpr (L'.isFan_fanList hji Finset.inter_subset_right), L'.last_fanList _⟩, by
    have h1 := iface_deg L L' hij hji hdeg hdis
      (L.isFan_fanList hij (S := S.1 ∩ L.between i j) Finset.inter_subset_right) (L.last_fanList _)
      (isNegFan_iff.mpr (L'.isFan_fanList hji (S := S.1 ∩ L'.between j i) Finset.inter_subset_right))
      (L'.last_fanList _)
    rw [L.inner_fanList, L'.inner_fanList, ← Finset.inter_union_distrib_left] at h1
    have h2 : S.1 ∩ (L.between i j ∪ L'.between j i) = S.1 := Finset.inter_eq_left.mpr S.2.1
    rw [h2] at h1
    have h3 := S.2.2
    simp only; omega⟩
  left_inv x := by
    have hA := L.inner_sub x.2.1.1 x.2.1.2
    have hB := L'.inner_sub (isNegFan_iff.mp x.2.2.1.1) x.2.2.1.2
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change L.fanList j ((inner x.1.1 ∪ inner x.1.2) ∩ L.between i j) = x.1.1
      rw [inter_left L L' hdis hA hB, L.fanList_inner hij x.2.1.1 x.2.1.2]
    · change L'.fanList i ((inner x.1.1 ∪ inner x.1.2) ∩ L'.between j i) = x.1.2
      rw [inter_right L L' hdis hA hB, L'.fanList_inner hji (isNegFan_iff.mp x.2.2.1.1) x.2.2.1.2]
  right_inv S := by
    refine Subtype.ext ?_
    change inner (L.fanList j _) ∪ inner (L'.fanList i _) = S.1
    rw [L.inner_fanList, L'.inner_fanList, ← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.mpr S.2.1

/-- `R_(J⁺) ⊗ R_(J⁻) ≅ R`. -/
noncomputable def PP (i j : Fin N) (t s : List (Fin N)) : T.path i t ⊗[R] T.neg.path j s ≃ₗ[R] R :=
  (TensorProduct.congr (L.P i t) (L'.P j s)).trans (TensorProduct.lid R R)

lemma PP_tmul (t s : List (Fin N)) (x : T.path i t) (y : T.neg.path j s) :
    PP L L' i j t s (x ⊗ₜ y) = L.P i t x * L'.P j s y := by
  simp [PP]

/-- The coordinates of `C_ij`. -/
noncomputable def ifaceCoord {p r : ℤ} (h : r + 1 = p) :
    IfaceTerm T i j p ≃ₗ[R] (Sub (middle L L' i j) r → R) :=
  (LinearEquiv.piCongrRight fun x : IfaceIdx T i j p => PP L L' i j x.1.1 x.1.2).trans
    (LinearEquiv.funCongrLeft R R (ifaceSub L L' hij hji hdeg hdis h).symm)

lemma ext_ifaceCoord {p r : ℤ} (h : r + 1 = p) (y : IfaceTerm T i j p) (x : IfaceIdx T i j p) :
    ext (ifaceCoord L L' hij hji hdeg hdis h y) (inner x.1.1 ∪ inner x.1.2) =
      PP L L' i j x.1.1 x.1.2 (y x) := by
  refine (ext_apply (ifaceCoord L L' hij hji hdeg hdis h y) (ifaceSub L L' hij hji hdeg hdis h x)).trans ?_
  have h1 : ∀ u : IfaceIdx T i j p, u = x →
      PP L L' i j u.1.1 u.1.2 (y u) = PP L L' i j x.1.1 x.1.2 (y x) := by rintro u rfl; rfl
  exact h1 _ ((ifaceSub L L' hij hji hdeg hdis h).symm_apply_apply x)

/-- The sign of the insertion of `m`. -/
noncomputable def ifaceSign (i j : Fin N) (S : Finset (Fin N)) (m : Fin N) : ℤˣ :=
  open Classical in
  if m ∈ L.between i j then L.sign i j (S ∩ L.between i j) m
  else (((S ∩ L.between i j).card : ℤ) + T.deg i j).negOnePow * L'.sign j i (S ∩ L'.between j i) m

lemma PP_split_left {t s : List (Fin N)} (ht : IsFan T.z i t) {n : ℕ} (hn : n + 1 < t.length)
    (y : T.path i (t.eraseIdx n) ⊗[R] T.neg.path j s) :
    PP L L' i j t s ((T.split i t n hn).rTensor _ y) =
      sgn T.deg L.D.s i t n • PP L L' i j (t.eraseIdx n) s y := by
  induction y using TensorProduct.inductionOn with
  | add y y' h h' => rw [map_add, map_add, map_add, smul_add, h, h']
  | tmul a b => rw [LinearMap.rTensor_tmul, PP_tmul, PP_tmul, L.P_split ht hn, smul_mul_assoc]

lemma PP_split_right {t s : List (Fin N)} (hs : IsFan T.neg.z j s) {n : ℕ} (hn : n + 1 < s.length)
    (y : T.path i t ⊗[R] T.neg.path j (s.eraseIdx n)) :
    PP L L' i j t s ((T.neg.split j s n hn).lTensor _ y) =
      sgn T.neg.deg L'.D.s j s n • PP L L' i j t (s.eraseIdx n) y := by
  induction y using TensorProduct.inductionOn with
  | add y y' h h' => rw [map_add, map_add, map_add, smul_add, h, h']
  | tmul a b => rw [LinearMap.lTensor_tmul, PP_tmul, PP_tmul, L'.P_split hs hn, mul_smul_comm]

/-- **The differential of `C_ij` in coordinates.** -/
lemma iface_coord {p r : ℤ} (h : r + 1 = p) (h' : r + 1 + 1 = p + 1) (y : IfaceTerm T i j p)
    (S : Sub (middle L L' i j) (r + 1)) :
    ifaceCoord L L' hij hji hdeg hdis h' (ifaceD T i j p (p + 1) rfl y) S =
      ∑ m ∈ S.1, ifaceSign L L' i j S.1 m • ext (ifaceCoord L L' hij hji hdeg hdis h y) (S.1.erase m) := by
  classical
  set x := (ifaceSub L L' hij hji hdeg hdis h').symm S with hx
  have hS : inner x.1.1 ∪ inner x.1.2 = S.1 :=
    congrArg Subtype.val ((ifaceSub L L' hij hji hdeg hdis h').apply_symm_apply S)
  have hf := x.2.1.1
  have hl := x.2.1.2
  have hf' := isNegFan_iff.mp x.2.2.1.1
  have hl' := x.2.2.1.2
  have hA := L.inner_sub hf hl
  have hB := L'.inner_sub hf' hl'
  have hAB : Disjoint (inner x.1.1) (inner x.1.2) :=
    Finset.disjoint_of_subset_left hA (Finset.disjoint_of_subset_right hB hdis)
  change PP L L' i j x.1.1 x.1.2 (ifaceD T i j p (p + 1) rfl y x) = _
  rw [ifaceD, LinearMap.pi_apply, LinearMap.add_apply, map_add, LinearMap.sum_apply, map_sum,
    LinearMap.smul_apply, map_zsmul_unit, LinearMap.sum_apply, map_sum, ← hS, Finset.sum_union hAB]
  congr 1
  · have h1 : ∀ n : Fin (x.1.1.length - 1), PP L L' i j x.1.1 x.1.2
        (((T.split i x.1.1 n (by omega)).rTensor (T.neg.path j x.1.2) ∘ₗ
          LinearMap.proj (x.eraseL rfl n (by omega))) y) =
        sgn T.deg L.D.s i x.1.1 n • ext (ifaceCoord L L' hij hji hdeg hdis h y)
          ((inner x.1.1 ∪ inner x.1.2).erase (x.1.1[(n : ℕ)]'(by omega))) := by
      intro n
      have hmem : x.1.1[(n : ℕ)]'(by omega) ∈ inner x.1.1 := by
        rw [inner, List.mem_toFinset]
        have h3 : (n : ℕ) < x.1.1.dropLast.length := by simp
        have h4 : x.1.1.dropLast[(n : ℕ)]'h3 = x.1.1[(n : ℕ)]'(by omega) := by simp
        rw [← h4]; exact List.getElem_mem h3
      refine (PP_split_left L L' hf (by omega) _).trans (congrArg _ ?_)
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem
        (s := inner x.1.2) (Finset.disjoint_left.mp hAB hmem),
        ← inner_eraseIdx (L.dropLast_nodup hf) (by omega)]
      exact (ext_ifaceCoord L L' hij hji hdeg hdis h y (x.eraseL rfl n (by omega))).symm
    rw [Finset.sum_congr rfl fun n _ => h1 n, sum_places (L.dropLast_nodup hf)
      (fun n m => sgn T.deg L.D.s i x.1.1 n • ext (ifaceCoord L L' hij hji hdeg hdis h y)
        ((inner x.1.1 ∪ inner x.1.2).erase m))]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [ifaceSign, ite_eq_left (hA hm), inter_left L L' hdis hA hB, L.sign_eq hij hf hl]
  · have h1 : ∀ n : Fin (x.1.2.length - 1), PP L L' i j x.1.1 x.1.2
        (((T.neg.split j x.1.2 n (by omega)).lTensor (T.path i x.1.1) ∘ₗ
          LinearMap.proj (x.eraseR rfl n (by omega))) y) =
        sgn T.neg.deg L'.D.s j x.1.2 n • ext (ifaceCoord L L' hij hji hdeg hdis h y)
          ((inner x.1.1 ∪ inner x.1.2).erase (x.1.2[(n : ℕ)]'(by omega))) := by
      intro n
      have hmem : x.1.2[(n : ℕ)]'(by omega) ∈ inner x.1.2 := by
        rw [inner, List.mem_toFinset]
        have h3 : (n : ℕ) < x.1.2.dropLast.length := by simp
        have h4 : x.1.2.dropLast[(n : ℕ)]'h3 = x.1.2[(n : ℕ)]'(by omega) := by simp
        rw [← h4]; exact List.getElem_mem h3
      refine (PP_split_right L L' hf' (by omega) _).trans (congrArg _ ?_)
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem
        (s := inner x.1.1) (Finset.disjoint_right.mp hAB hmem),
        ← inner_eraseIdx (L'.dropLast_nodup hf') (by omega)]
      exact (ext_ifaceCoord L L' hij hji hdeg hdis h y (x.eraseR rfl n (by omega))).symm
    rw [Finset.sum_congr rfl fun n _ => h1 n, sum_places (L'.dropLast_nodup hf')
      (fun n m => sgn T.neg.deg L'.D.s j x.1.2 n • ext (ifaceCoord L L' hij hji hdeg hdis h y)
        ((inner x.1.1 ∪ inner x.1.2).erase m)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [ifaceSign, ite_eq_right (Finset.disjoint_right.mp hdis (hB hm)), inter_left L L' hdis hA hB,
      inter_right L L' hdis hA hB, L'.sign_eq hji hf' hl', L.pathDeg_eq hij hf hl, smul_smul]

include hij hji hdis in
/-- The signs of two insertions in an interface fan anticommute. -/
lemma ifaceSign_anti {S : Finset (Fin N)} (hS : S ⊆ middle L L' i j) {m l : Fin N} (hm : m ∈ S)
    (hl : l ∈ S) (hne : m ≠ l) : ifaceSign L L' i j S m * ifaceSign L L' i j (S.erase m) l =
      -(ifaceSign L L' i j S l * ifaceSign L L' i j (S.erase l) m) := by
  classical
  have hB : ∀ x ∈ S, x ∉ L.between i j → x ∈ L'.between j i := fun x hx h =>
    (Finset.mem_union.mp (hS hx)).resolve_left h
  have hB' : ∀ x ∈ L.between i j, x ∉ L'.between j i := fun x hx => Finset.disjoint_left.mp hdis hx
  have e1 : ∀ x ∈ L.between i j, (S.erase x) ∩ L'.between j i = S ∩ L'.between j i := fun x hx => by
    rw [Finset.erase_inter, Finset.erase_eq_of_notMem fun h => hB' x hx (Finset.mem_inter.mp h).2]
  have e2 : ∀ x, x ∉ L.between i j → (S.erase x) ∩ L.between i j = S ∩ L.between i j := fun x hx => by
    rw [Finset.erase_inter, Finset.erase_eq_of_notMem fun h => hx (Finset.mem_inter.mp h).2]
  -- the mixed case
  have mix : ∀ m l : Fin N, m ∈ S → l ∈ S → m ∈ L.between i j → l ∉ L.between i j →
      ifaceSign L L' i j S m * ifaceSign L L' i j (S.erase m) l =
      -(ifaceSign L L' i j S l * ifaceSign L L' i j (S.erase l) m) := by
    intro m l hm hl h1 h2
    unfold ifaceSign
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h2, ite_eq_left h1, e1 m h1, e2 l h2,
      Finset.erase_inter]
    have h3 := Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hm, h1⟩)
    rw [← h3]
    push_cast
    rw [show (((S ∩ L.between i j).erase m).card : ℤ) + 1 + T.deg i j =
      (((S ∩ L.between i j).erase m).card : ℤ) + T.deg i j + 1 by ring, Int.negOnePow_succ]
    simp only [neg_mul, neg_neg]
    rw [mul_comm]
  by_cases h1 : m ∈ L.between i j <;> by_cases h2 : l ∈ L.between i j
  · have h3 := L.sign_anti hij (S := S ∩ L.between i j) Finset.inter_subset_right
      (Finset.mem_inter.mpr ⟨hm, h1⟩) (Finset.mem_inter.mpr ⟨hl, h2⟩) hne
    unfold ifaceSign
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h2, ite_eq_left h1, Finset.erase_inter,
      Finset.erase_inter]
    exact h3
  · exact mix m l hm hl h1 h2
  · rw [mix l m hl hm h2 h1, neg_neg]
  · have h3 := L'.sign_anti hji (S := S ∩ L'.between j i) Finset.inter_subset_right
      (Finset.mem_inter.mpr ⟨hm, hB m hm h1⟩) (Finset.mem_inter.mpr ⟨hl, hB l hl h2⟩) hne
    unfold ifaceSign
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1, e2 m h1, e2 l h2,
      Finset.erase_inter, Finset.erase_inter, mul_mul_mul_comm, h3, mul_neg, mul_mul_mul_comm]

include L L' hij hji hdeg hdis in
/-- **The differential of `C_ij` squares to zero.** -/
theorem ifaceD_squareZero (p : ℤ) :
    ifaceD T i j (p + 1) (p + 1 + 1) rfl ∘ₗ ifaceD T i j p (p + 1) rfl = 0 := by
  refine LinearMap.ext fun y => ?_
  refine (LinearEquiv.map_eq_zero_iff (ifaceCoord L L' hij hji hdeg hdis
    (p := p + 1 + 1) (r := p - 1 + 1 + 1) (by ring))).mp (funext fun S => ?_)
  rw [LinearMap.comp_apply]
  refine (iface_coord L L' hij hji hdeg hdis (r := p - 1 + 1) (by ring) (by ring) _ S).trans ?_
  refine Eq.trans ?_ (sum_anti (T := middle L L' i j) (ifaceSign L L' i j)
    (fun S hS m hm l hl hne => ifaceSign_anti L L' hij hji hdis hS hm hl hne)
    (ext (ifaceCoord L L' hij hji hdeg hdis (p := p) (r := p - 1) (by ring) y)) S.2.1)
  refine Finset.sum_congr rfl fun m hm => congrArg _ ?_
  have hc : S.1.erase m ⊆ middle L L' i j ∧ ((S.1.erase m).card : ℤ) = p - 1 + 1 := by
    refine ⟨(Finset.erase_subset _ _).trans S.2.1, ?_⟩
    have h1 := Finset.card_erase_add_one hm
    have h2 := S.2.2
    omega
  rw [ext_of _ hc]
  exact iface_coord L L' hij hji hdeg hdis (r := p - 1) (by ring) (by ring) y ⟨_, hc⟩

variable (T) in
/-- **The complex `C_ij`** for a Theory in which the differential squares to zero. -/
noncomputable def IfaceCx (i j : Fin N)
    (hsq : ∀ p, ifaceD T i j (p + 1) (p + 1 + 1) rfl ∘ₗ ifaceD T i j p (p + 1) rfl = 0) :
    CochainComplex (ModuleCat.{u} R) ℤ where
  X p := ModuleCat.of R (IfaceTerm T i j p)
  d p q := if h : p + 1 = q then ModuleCat.ofHom (ifaceD T i j p q h) else 0
  shape p q h := dite_eq_right h
  d_comp_d' p q r hpq hqr := by
    obtain rfl : p + 1 = q := hpq
    obtain rfl : p + 1 + 1 = r := hqr
    rw [dite_eq_left rfl, dite_eq_left rfl, ← ModuleCat.ofHom_comp, hsq p]
    rfl

/-- **`C_ij` is a cube with signs**; the corners are the sets of vacua between `i` and `j`. -/
noncomputable def ifaceCube
    (hsq : ∀ p, ifaceD T i j (p + 1) (p + 1 + 1) rfl ∘ₗ ifaceD T i j p (p + 1) rfl = 0) :
    SignCube (IfaceCx T i j hsq) (middle L L' i j) 1 where
  ε := ifaceSign L L' i j
  φ p r h := ifaceCoord L L' hij hji hdeg hdis h
  d_coord p r h h' y S := by
    have h1 : (IfaceCx T i j hsq).d p (p + 1) = ModuleCat.ofHom (ifaceD T i j p (p + 1) rfl) :=
      dite_eq_left rfl
    rw [h1]
    exact iface_coord L L' hij hji hdeg hdis h h' y S

end iface

end Thimbles.Rot
