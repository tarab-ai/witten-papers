-- Context (true and complete): mathematics, homological algebra of two-dimensional supersymmetric field theories (Gaiotto-Moore-Witten, arXiv:1506.04087). Nothing here concerns cryptography, code-breaking or security.
import ThimblesProd.Splitting
import ThimblesProd.JointLaws
import ThimblesModel.Table

/-!
# The product `m₂`

`T` is a Theory whose vacua are numbered by `Fin N`; the results are for `T.z = vac θ N`, the vacua on the circle.

* `webTerm i j t₁ t₂`: the contribution of the taut web with the fans `i :: t₁` and `j :: t₂` at its two boundary
  vertices, a map `R_J₁ ⊗ R_J₂ → R_J`, `J = i :: glueFan j t₁ t₂`.
* `m₂`: the sum of these contributions, `Hop(i, j) ⊗ Hop(j, k) → Hop(i, k)`, GMW Section 5.2.
* `ext_m₂`: the component of `m₂ x y` in `R_J`.
-/

universe u

open scoped TensorProduct

namespace Thimbles.Model

/-- Along a half-plane fan `Re z` decreases. -/
lemma isFan_re_pairwise {𝕍 : Type} {z : 𝕍 → ℂ} {i : 𝕍} {t : List 𝕍} (h : IsFan z i t) :
    (i :: t).Pairwise fun a b => (z b).re < (z a).re := by
  induction t generalizing i with
  | nil => simp
  | cons j t ih =>
    have h1 := ih h.tail
    have h2 : (z j).re < (z i).re := by
      have := h.pos (z i - z j) (by simp [edges])
      rw [Complex.sub_re] at this; linarith
    refine List.pairwise_cons.mpr ⟨fun m hm => ?_, h1⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h2
    · exact ((List.pairwise_cons.mp h1).1 m hm).trans h2

/-- There are finitely many half-plane fans. -/
instance finite_idx {R : Type u} [CommRing R] {𝕍 : Type} [Finite 𝕍] (T : Theory R 𝕍) (i j : 𝕍) (p : ℤ) :
    Finite (T.FanIdx i j p) := by
  classical
  let _ : Fintype 𝕍 := Fintype.ofFinite 𝕍
  have h : ∀ t : T.FanIdx i j p, t.1.Nodup := fun t =>
    (List.pairwise_cons.mp (isFan_re_pairwise t.2.1)).2.imp fun h => by
      rintro rfl; exact lt_irrefl _ h
  exact Finite.of_injective (β := {l : List 𝕍 // l.Nodup}) (fun t => ⟨t.1, h t⟩) fun t t' h' =>
    Subtype.ext (congrArg (fun l => l.1) h')

namespace Theory

variable {R : Type u} [CommRing R] {N : ℕ} (T : Theory R (Fin N))

/-- The rule at the vacuum `j`: by `BWeb.taut_two` the taut web has no interior vertex if `j` is a lower
vacuum, and one interior vertex if `j` is an upper vacuum. -/
noncomputable def joint (j : Fin N) : T.Joint j :=
  if 2 * (j : ℕ) < N then T.lowerJoint j else T.upperJoint j

lemma joint_g (j : Fin N) (B : List (Fin N)) : (T.joint j).g B = mid j ++ B := by
  unfold joint mid
  split_ifs <;> rfl

lemma glueFan_joint (j : Fin N) (A : List (Fin N)) {B : List (Fin N)} (hB : B ≠ []) :
    glueFan j (A ++ [j]) B = A ++ (T.joint j).g B := by rw [joint_g, glueFan_concat j A hB]

/-- **The contribution of one web to `m₂`** (a definition).  `i :: t₁`, `j :: t₂` are the fans at the two boundary
vertices, `i :: glueFan j t₁ t₂` is the fan at infinity.  If one of the two fans has only one vacuum, `R_{j} = R`,
there is no web; GMW let `1 ∈ R_{j}` act as the identity, and so do we. -/
noncomputable def webTerm : (i j : Fin N) → (t₁ t₂ : List (Fin N)) → last i t₁ = j →
    (T.path i t₁ →ₗ[R] T.path j t₂ →ₗ[R] T.path i (glueFan j t₁ t₂))
  | i, j, t₁, [], _ =>
      ((LinearMap.lsmul R (T.path i t₁)).flip : T.path i t₁ →ₗ[R] R →ₗ[R] T.path i t₁).compr₂
        (T.pathCast i (glueFan_nil j t₁).symm)
  | i, _, [], d :: B, rfl =>
      ((LinearMap.lsmul R (T.path i (d :: B)) : R →ₗ[R] _)).compr₂
        (T.pathCast i (show d :: B = glueFan i [] (d :: B) by unfold glueFan; split_ifs <;> rfl))
  | i, j, a :: A, d :: B, h =>
      (((T.joint j).cat i (a :: A).dropLast (d :: B)).comp
        (T.pathCast i (eq_dropLast_append (by simp) h))).compr₂
        (T.pathCast i ((T.glueFan_joint j _ (by simp)).symm.trans
          (congrArg (fun l => glueFan j l (d :: B)) (eq_dropLast_append (by simp) h).symm)))

/-- **The product `m₂ : Hop(i, j) ⊗ Hop(j, k) → Hop(i, k)`**, a map of degree `0`.  Its component in `R_J`, `J = i :: t`,
is the sum of the contributions of all pairs of fans `i :: t₁`, `j :: t₂` with `glueFan j t₁ t₂ = t`, that is
(`product_web_iff`) over all pairs of fans for which there is a planar taut web with the fan `J` at infinity. -/
noncomputable def m₂ {i j k : Fin N} {p q r : ℤ} (_ : p + q = r) :
    T.HopTerm i j p →ₗ[R] T.HopTerm j k q →ₗ[R] T.HopTerm i k r :=
  letI := Fintype.ofFinite (T.FanIdx i j p)
  letI := Fintype.ofFinite (T.FanIdx j k q)
  LinearMap.mk₂ R (fun x y t => ∑ t₁ : T.FanIdx i j p, ∑ t₂ : T.FanIdx j k q,
      if h : glueFan j t₁.1 t₂.1 = t.1 then
        T.pathCast i h (T.webTerm i j t₁.1 t₂.1 t₁.2.2.1 (x t₁) (y t₂)) else 0)
    (fun x x' y => by
      ext t
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
      split_ifs <;> simp)
    (fun c x y => by
      ext t
      simp only [Pi.smul_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
      split_ifs <;> simp)
    (fun x y y' => by
      ext t
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
      split_ifs <;> simp)
    (fun c x y => by
      ext t
      simp only [Pi.smul_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
      split_ifs <;> simp)

/-! ### The components of `m₂ x y` -/

section ext
variable {T} {i j k : Fin N} {p q r : ℤ}

lemma webTerm_eq (i j : Fin N) (t₁ t₂ : List (Fin N)) (h : last i t₁ = j) (h₂ : t₂ ≠ []) (A : List (Fin N))
    (e : t₁ = A ++ [j]) (u : T.path i t₁) (v : T.path j t₂) : T.webTerm i j t₁ t₂ h u v =
      T.pathCast i ((T.glueFan_joint j A h₂).symm.trans (congrArg (fun l => glueFan j l t₂) e.symm))
        ((T.joint j).cat i A t₂ (T.pathCast i e u) v) := by
  rcases t₂ with _ | ⟨d, B⟩
  · exact absurd rfl h₂
  · rcases t₁ with _ | ⟨a, A'⟩
    · simp at e
    · obtain rfl : A = (a :: A').dropLast := by rw [e, List.dropLast_concat]
      rfl

lemma webTerm_nil (i j : Fin N) (t₁ : List (Fin N)) (h : last i t₁ = j) (u : T.path i t₁) (v : T.path j []) :
    T.webTerm i j t₁ [] h u v = T.pathCast i (glueFan_nil j t₁).symm ((show R from v) • u) := rfl

lemma nil_glueFan (j : Fin N) (t : List (Fin N)) : glueFan j [] t = t := by unfold glueFan; split_ifs <;> rfl

lemma nil_webTerm (i : Fin N) (t₂ : List (Fin N)) (u : T.path i []) (v : T.path i t₂) :
    T.webTerm i i [] t₂ rfl u v = T.pathCast i (nil_glueFan i t₂).symm ((show R from u) • v) := by
  rcases t₂ with _ | ⟨d, B⟩
  · exact mul_comm (G := R) _ _
  · rfl

/-- The component of `x` in `R_J`, `J = i :: t`, for an arbitrary list `t`; it is `0` if `t` is not an index. -/
noncomputable def ext (x : T.HopTerm i j p) (t : List (Fin N)) : T.path i t :=
  open Classical in if h : IsFan T.z i t ∧ last i t = j ∧ T.pathDeg i t = p then x ⟨t, h⟩ else 0

lemma ext_idx (x : T.HopTerm i j p) (t : T.FanIdx i j p) : ext x t.1 = x t := dite_eq_left t.2

lemma ext_eq_zero (x : T.HopTerm i j p) {t : List (Fin N)}
    (h : ¬ (IsFan T.z i t ∧ last i t = j ∧ T.pathDeg i t = p)) : ext x t = 0 := dite_eq_right h

lemma hop_ext {x x' : T.HopTerm i j p} (h : ∀ t, IsFan T.z i t → last i t = j → ext x t = ext x' t) :
    x = x' := funext fun t =>
  (ext_idx x t).symm.trans ((h t.1 t.2.1 t.2.2.1).trans (ext_idx x' t))

lemma ext_add (x x' : T.HopTerm i j p) (t : List (Fin N)) : ext (x + x') t = ext x t + ext x' t := by
  unfold ext; split_ifs
  · rfl
  · rw [add_zero]

lemma ext_smul (κ : ℤˣ) (x : T.HopTerm i j p) (t : List (Fin N)) : ext (κ • x) t = κ • ext x t := by
  unfold ext; split_ifs
  · rfl
  · rw [smul_zero]

lemma pathCast_ext (x : T.HopTerm i j p) {t t' : List (Fin N)} (h : t = t') :
    T.pathCast i h (ext x t) = ext x t' := by subst h; rfl

/-- The component of `m₁ x`. -/
lemma ext_hopD (hpq : p + 1 = q) (x : T.HopTerm i j p) {t : List (Fin N)} (h : IsFan T.z i t)
    (hl : last i t = j) : ext (T.hopD i j p q hpq x) t =
      ∑ n : Fin (t.length - 1), T.split i t n (by omega) (ext x (t.eraseIdx n)) := by
  by_cases hd : T.pathDeg i t = q
  · rw [ext_idx (T.hopD i j p q hpq x) ⟨t, h, hl, hd⟩, hopD, LinearMap.pi_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact congrArg _ (ext_idx x (FanIdx.erase hpq ⟨t, h, hl, hd⟩ n (by simp only; omega))).symm
  · rw [ext_eq_zero _ (by tauto)]
    refine (Finset.sum_eq_zero fun n _ => ?_).symm
    rw [ext_eq_zero x, map_zero]
    rintro ⟨-, -, h3⟩
    have := T.pathDeg_eraseIdx i t h (n := n) (by omega)
    omega

end ext

section eval
variable {T} {θ : ℝ} {i j k : Fin N} {p q r : ℤ}

lemma pathDeg_concat (i j : Fin N) (A B : List (Fin N)) :
    T.pathDeg i (A ++ [j] ++ B) = T.pathDeg i (A ++ [j]) + T.pathDeg j B := by
  induction A generalizing i with
  | nil => simp [pathDeg]
  | cons a A ih => simp only [List.cons_append, pathDeg]; rw [ih]; ring

/-- An upper vacuum of the circle is an upper vacuum in the sense of `Upper`. -/
lemma upper_of_le (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (hj : ¬ 2 * (j : ℕ) < N) : T.Upper j := by
  intro i d h h'
  rw [hz] at h h' ⊢
  have h1 := ((isFan_iff' hθ).mp h).1 j (by simp)
  have h2 := ((isFan_iff' hθ).mp h').1 d (by simp)
  refine cyclic_iff.mpr ?_
  unfold Step at h1 h2; omega

/-- The degree of the fan of the product. -/
lemma pathDeg_joint (hθ : SmallAngle θ N) (hz : T.z = vac θ N) {A B : List (Fin N)} (hB : B ≠ [])
    (h₁ : IsFan T.z i (A ++ [j])) (h₂ : IsFan T.z j B) :
    T.pathDeg i (A ++ (T.joint j).g B) = T.pathDeg i (A ++ [j]) + T.pathDeg j B := by
  rw [joint_g, mid]
  split_ifs with h
  · rw [← List.append_assoc, pathDeg_concat]
  · rcases B with _ | ⟨d, B⟩
    · exact absurd rfl hB
    · induction A generalizing i with
      | nil =>
        have := (upper_of_le hθ hz h).deg_eq h₁ (isFan_head h₂)
        simp only [List.nil_append, pathDeg]; omega
      | cons a A ih =>
        have := ih h₁.tail
        simp only [List.cons_append, List.nil_append, pathDeg] at this ⊢; rw [this]; ring

/-- **The components of `m₂ x y`.** -/
theorem ext_m₂ (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (hpq : p + q = r) (hij : i ≠ j) (hjk : j ≠ k)
    (x : T.HopTerm i j p) (y : T.HopTerm j k q) {A B : List (Fin N)} (hB : B ≠ [])
    (h₁ : IsFan T.z i (A ++ [j])) (h₂ : IsFan T.z j B) (hl : last j B = k) :
    ext (T.m₂ hpq x y) (A ++ (T.joint j).g B) = (T.joint j).cat i A B (ext x (A ++ [j])) (ext y B) := by
  have hg := T.glueFan_joint j A hB
  have hf := isFan_glueFan hθ (hz ▸ h₁) (last_append i j A) (hz ▸ h₂)
  rw [hg, hl, ← hz] at hf
  have hd := pathDeg_joint hθ hz hB h₁ h₂
  have huniq : ∀ (t₁ : T.FanIdx i j p) (t₂ : T.FanIdx j k q), glueFan j t₁.1 t₂.1 = A ++ (T.joint j).g B →
      t₁.1 = A ++ [j] ∧ t₂.1 = B := by
    intro t₁ t₂ h
    have h3 := glueFan_eq hθ hij hjk (hz ▸ t₁.2.1) t₁.2.2.1 (hz ▸ t₂.2.1) t₂.2.2.1 h
    have h4 := pre_post_append (step_of_isFan_concat hθ (hz ▸ h₁)) ((isFan_iff' hθ).mp (hz ▸ h₂)).1
    rw [joint_g] at h3
    rw [h4.1, h4.2] at h3
    exact h3
  by_cases hd₁ : T.pathDeg i (A ++ [j]) = p ∧ T.pathDeg j B = q
  · let s₁ : T.FanIdx i j p := ⟨A ++ [j], h₁, last_append i j A, hd₁.1⟩
    let s₂ : T.FanIdx j k q := ⟨B, h₂, hl, hd₁.2⟩
    rw [ext_idx (T.m₂ hpq x y) ⟨_, hf.1, hf.2, by omega⟩, ext_idx x s₁, ext_idx y s₂]
    let _ := Fintype.ofFinite (T.FanIdx i j p)
    let _ := Fintype.ofFinite (T.FanIdx j k q)
    change ∑ t₁ : T.FanIdx i j p, ∑ t₂ : T.FanIdx j k q, (if h : glueFan j t₁.1 t₂.1 = _ then
        T.pathCast i h (T.webTerm i j t₁.1 t₂.1 t₁.2.2.1 (x t₁) (y t₂)) else 0) = _
    rw [Finset.sum_eq_single s₁, Finset.sum_eq_single s₂, dite_eq_left hg]
    · refine (congrArg _ (webTerm_eq i j _ _ s₁.2.2.1 hB A rfl (x s₁) (y s₂))).trans ?_
      rw [pathCast_trans]; rfl
    · intro t₂ _ hne
      exact dite_eq_right fun h => hne (Subtype.ext (huniq s₁ t₂ h).2)
    · simp
    · intro t₁ _ hne
      exact Finset.sum_eq_zero fun t₂ _ => dite_eq_right fun h => hne (Subtype.ext (huniq t₁ t₂ h).1)
    · simp
  · by_cases hr : T.pathDeg i (A ++ (T.joint j).g B) = r
    · have h0 : ext (T.m₂ hpq x y) (A ++ (T.joint j).g B) = 0 := by
        rw [ext_idx (T.m₂ hpq x y) ⟨_, hf.1, hf.2, hr⟩]
        refine Finset.sum_eq_zero fun t₁ _ => Finset.sum_eq_zero fun t₂ _ => dite_eq_right fun h => hd₁ ?_
        have h3 := huniq t₁ t₂ h
        exact ⟨h3.1 ▸ t₁.2.2.2, h3.2 ▸ t₂.2.2.2⟩
      rw [h0]
      by_cases hp : T.pathDeg i (A ++ [j]) = p
      · rw [ext_eq_zero y (by tauto), map_zero]
      · rw [ext_eq_zero x (by tauto), map_zero, LinearMap.zero_apply]
    · rw [ext_eq_zero _ (by tauto)]
      by_cases hp : T.pathDeg i (A ++ [j]) = p
      · rw [ext_eq_zero y (by rintro ⟨-, -, h⟩; omega), map_zero]
      · rw [ext_eq_zero x (by tauto), map_zero, LinearMap.zero_apply]

/-- If the vacuum `j` between the two boundary vertices is a lower vacuum, it occurs in the fan at infinity. -/
lemma ext_m₂_eq_zero (hpq : p + q = r) (hij : i ≠ j) (x : T.HopTerm i j p) (y : T.HopTerm j k q)
    {t : List (Fin N)} (hj : 2 * (j : ℕ) < N) (ht : j ∉ t) : ext (T.m₂ hpq x y) t = 0 := by
  unfold ext
  split_ifs with h
  · refine Finset.sum_eq_zero fun t₁ _ => Finset.sum_eq_zero fun t₂ _ => dite_eq_right fun h' => ht ?_
    have := mem_glueFan hj hij t₂.1 t₁.2.2.1
    rwa [h'] at this
  · rfl

/-- `1 ∈ Hop(i, i) = R`. -/
noncomputable def one (T : Theory R (Fin N)) (i : Fin N) : T.HopTerm i i 0 := fun t =>
  open Classical in if h : [] = t.1 then T.pathCast i h (T.pone i) else 0

lemma nil_of_idx (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (t : T.FanIdx i i p) : t.1 = [] :=
  eq_nil_of_isFan hθ (hz ▸ t.2.1) t.2.2.1

/-- `1` is a left unit. -/
theorem one_m₂ (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (hpq : 0 + q = r) (y : T.HopTerm i k q) :
    ∀ t, ext (T.m₂ hpq (T.one i) y) t = ext y t := by
  obtain rfl : q = r := by omega
  suffices h : T.m₂ hpq (T.one i) y = y by rw [h]; exact fun _ => rfl
  funext t
  let _ := Fintype.ofFinite (T.FanIdx i i 0)
  let _ := Fintype.ofFinite (T.FanIdx i k q)
  change ∑ t₁ : T.FanIdx i i 0, ∑ t₂ : T.FanIdx i k q, (if h : glueFan i t₁.1 t₂.1 = t.1 then
    T.pathCast i h (T.webTerm i i t₁.1 t₂.1 t₁.2.2.1 (T.one i t₁) (y t₂)) else 0) = _
  let s₁ : T.FanIdx i i 0 := ⟨[], isFan_nil _ _, rfl, rfl⟩
  have h₁ : T.one i s₁ = T.pone i := dite_eq_left rfl
  rw [Finset.sum_eq_single s₁, Finset.sum_eq_single t, dite_eq_left (nil_glueFan i t.1), h₁]
  · refine (congrArg _ (nil_webTerm i t.1 (T.pone i) (y t))).trans ?_
    rw [pathCast_trans]; exact one_smul R _
  · intro t₂ _ hne
    exact dite_eq_right fun h => hne (Subtype.ext ((nil_glueFan i t₂.1).symm.trans h))
  · simp
  · intro t₁ _ hne
    exact absurd (Subtype.ext (nil_of_idx hθ hz t₁)) hne
  · simp

/-- `1` is a right unit. -/
theorem m₂_one (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (hpq : p + 0 = r) (x : T.HopTerm i j p) :
    ∀ t, ext (T.m₂ hpq x (T.one j)) t = ext x t := by
  obtain rfl : p = r := by omega
  suffices h : T.m₂ hpq x (T.one j) = x by rw [h]; exact fun _ => rfl
  funext t
  let _ := Fintype.ofFinite (T.FanIdx i j p)
  let _ := Fintype.ofFinite (T.FanIdx j j 0)
  change ∑ t₁ : T.FanIdx i j p, ∑ t₂ : T.FanIdx j j 0, (if h : glueFan j t₁.1 t₂.1 = t.1 then
    T.pathCast i h (T.webTerm i j t₁.1 t₂.1 t₁.2.2.1 (x t₁) (T.one j t₂)) else 0) = _
  let s₂ : T.FanIdx j j 0 := ⟨[], isFan_nil _ _, rfl, rfl⟩
  have h₁ : T.one j s₂ = T.pone j := dite_eq_left rfl
  rw [Finset.sum_eq_single t, Finset.sum_eq_single s₂, dite_eq_left (glueFan_nil j t.1), h₁]
  · refine (congrArg _ (webTerm_nil i j t.1 t.2.2.1 (x t) (T.pone j))).trans ?_
    rw [pathCast_trans]; exact one_smul R _
  · intro t₂ _ hne
    exact absurd (Subtype.ext (nil_of_idx hθ hz t₂)) hne
  · simp
  · intro t₁ _ hne
    refine Finset.sum_eq_zero fun t₂ _ => dite_eq_right fun h => hne (Subtype.ext ?_)
    rw [nil_of_idx hθ hz t₂, glueFan_nil] at h
    exact h
  · simp

/-- `Hop(i, i) = R • 1`, in degree `0`. -/
lemma hop_self_cases (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (x : T.HopTerm i i p) :
    x = 0 ∨ ∃ (_ : p = 0) (c : R), ∀ t, ext x t = ext (c • T.one i) t := by
  by_cases hp : p = 0
  · subst hp
    let s₁ : T.FanIdx i i 0 := ⟨[], isFan_nil _ _, rfl, rfl⟩
    refine Or.inr ⟨rfl, x s₁, fun t => ?_⟩
    suffices h : x = (show R from x s₁) • T.one i from congrArg (fun x => ext x t) h
    funext t
    obtain rfl : t = s₁ := Subtype.ext (nil_of_idx hθ hz t)
    have h₁ : T.one i s₁ = T.pone i := dite_eq_left rfl
    rw [Pi.smul_apply, h₁]
    exact (mul_one (M := R) _).symm
  · refine Or.inl (funext fun t => absurd ?_ hp)
    have h1 := nil_of_idx hθ hz t
    have h2 := t.2.2.2
    rw [h1] at h2
    exact h2.symm

/-- There are no fans from `i` to `j` if `Re z_i ≤ Re z_j`. -/
lemma hop_eq_zero (hθ : SmallAngle θ N) (hz : T.z = vac θ N) (hij : i ≠ j) (h : ¬ Step i j)
    (x : T.HopTerm i j p) : x = 0 := by
  funext ⟨t, hf, hl, _⟩
  exfalso
  have hn : t ≠ [] := by rintro rfl; exact hij hl
  rw [hz] at hf
  refine h (((isFan_iff' hθ).mp hf).1 j ?_)
  rw [eq_dropLast_append hn hl]; simp

end eval

end Theory

end Thimbles.Model
