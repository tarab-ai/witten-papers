/-
Copyright (c) 2026 Züri Bar Yochay. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Written by Claude / Operator: Züri Bar Yochay
-/
import Geomlib.Metric.GromovCompactness
import Geomlib.Manifold.Riemannian.PointedLimit

/-!
# Gromov's precompactness theorem for pointed spaces

A sequence of pointed metric spaces `(M i, p i)`, in which the number of points of an `ε`-separated
set in `ball (p i) R` is bounded for all `R` and `ε`, has a subsequence that converges to a proper
space in the pointed sense of Gromov and Hausdorff. The limit is the ultralimit of the sequence:
the points are the sequences `a i ∈ M i` with bounded distance from `p i`, and the distance is the
limit of `dist (a i) (b i)` along an ultrafilter.

## Main definitions

* `BoundedSeq M p`: the sequences with bounded distance from `p`, with the pseudo-distance of the
  ultralimit.
* `Ultralimit M p`: the ultralimit, a metric space; `Ultralimit.base` is its base point.

## Main statements

* `BoundedSeq.tendsto_dist`: the distances converge along the ultrafilter.
* The ultralimit is complete (an instance).
* `Ultralimit.exists_isometryEquiv_const`: the ultralimit of a constant sequence.
* `Ultralimit.properSpace`: it is proper if the numbers of separated points are bounded.
* `exists_subseq_isPointedLimit_of_card_le`: **Gromov's precompactness theorem**, pointed form.

## References

* M. Gromov, *Metric Structures for Riemannian and Non-Riemannian Spaces*, Proposition 5.2.
* D. Burago, Yu. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 8.1.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

universe w

/-- In a totally bounded set the number of points of an `ε`-separated subset is bounded. -/
theorem TotallyBounded.exists_card_le {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : TotallyBounded A) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ s : Finset X, ↑s ⊆ A →
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → ε ≤ dist a b) → s.card ≤ N := by
  obtain ⟨t, ht, hAt⟩ := totallyBounded_iff.1 hA (ε / 2) (half_pos hε)
  refine ⟨ht.toFinset.card, fun s hs hsε => ?_⟩
  have h1 : ∀ a ∈ s, ∃ b ∈ t, dist a b < ε / 2 := fun a ha => by
    simpa using hAt (hs ha)
  choose! g hg hag using h1
  refine Finset.card_le_card_of_injOn g (fun a ha => by simpa using hg a ha)
    fun a ha b hb hab => ?_
  by_contra hne
  have h2 := dist_triangle_right a b (g a)
  have h3 := hag b hb
  rw [← show g a = g b from hab] at h3
  linarith [hsε a ha b hb hne, hag a ha]

/-- The sequences `a i ∈ M i` whose distance from the base points `p i` is bounded. -/
def BoundedSeq (M : ℕ → Type w) [∀ i, MetricSpace (M i)] (p : ∀ i, M i) : Type w :=
  {a : ∀ i, M i // ∃ C, ∀ i, dist (a i) (p i) ≤ C}

namespace BoundedSeq

variable {M : ℕ → Type w} [∀ i, MetricSpace (M i)] {p : ∀ i, M i}

theorem exists_tendsto (a b : BoundedSeq M p) :
    ∃ d, Tendsto (fun i => dist (a.1 i) (b.1 i)) (hyperfilter ℕ) (𝓝 d) := by
  obtain ⟨C, hC⟩ := a.2
  obtain ⟨C', hC'⟩ := b.2
  obtain ⟨d, -, hd⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C + C')).ultrafilter_le_nhds
    ((hyperfilter ℕ).map fun i => dist (a.1 i) (b.1 i))
    (le_principal_iff.2 (univ_mem' (f := (hyperfilter ℕ : Filter ℕ)) fun i =>
      ⟨dist_nonneg, (dist_triangle_right _ _ (p i)).trans (add_le_add (hC i) (hC' i))⟩))
  exact ⟨d, hd⟩

/-- The limit of the distances along the ultrafilter. -/
instance : PseudoMetricSpace (BoundedSeq M p) where
  dist a b := (exists_tendsto a b).choose
  dist_self a := tendsto_nhds_unique (exists_tendsto a a).choose_spec (by simp)
  dist_comm a b := tendsto_nhds_unique (exists_tendsto a b).choose_spec (by
    simpa only [dist_comm] using (exists_tendsto b a).choose_spec)
  dist_triangle a b c := le_of_tendsto_of_tendsto' (exists_tendsto a c).choose_spec
    ((exists_tendsto a b).choose_spec.add (exists_tendsto b c).choose_spec)
    fun _ => dist_triangle _ _ _

/-- **The distances converge** along the ultrafilter to the distance in the ultralimit. -/
theorem tendsto_dist (a b : BoundedSeq M p) :
    Tendsto (fun i => dist (a.1 i) (b.1 i)) (hyperfilter ℕ) (𝓝 (dist a b)) :=
  (exists_tendsto a b).choose_spec

/-- The sequence of the base points. -/
def base (M : ℕ → Type w) [∀ i, MetricSpace (M i)] (p : ∀ i, M i) : BoundedSeq M p :=
  ⟨p, 0, fun i => (dist_self (p i)).le⟩

/-- **The space of bounded sequences is complete.** The limit of a Cauchy sequence `u` is a diagonal
sequence `i ↦ u (n i) i`. -/
instance : CompleteSpace (BoundedSeq M p) := by
  classical
  refine Metric.complete_of_convergent_controlled_sequences (fun n => 1 / (n + 1 : ℝ))
    (fun n => by positivity) fun u hu => ?_
  let A : ℕ → Set ℕ := fun n =>
    {i | n ≤ i ∧ ∀ k ≤ n, dist ((u k).1 i) ((u n).1 i) < 1 / (k + 1 : ℝ)}
  have hA : ∀ n, ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), i ∈ A n := fun n => by
    have h1 : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), n ≤ i :=
      Nat.hyperfilter_le_atTop (eventually_ge_atTop n)
    refine h1.and ((eventually_all_finite (finite_Iic n)).2 fun k hk => ?_)
    exact (tendsto_dist (u k) (u n)).eventually_lt_const (hu k k n le_rfl hk)
  let m : ℕ → ℕ := fun i => Nat.findGreatest (fun n => i ∈ A n) i
  have hm : ∀ i, i ∈ A (m i) := fun i =>
    Nat.findGreatest_spec (P := fun n => i ∈ A n) (Nat.zero_le i)
      ⟨Nat.zero_le i, fun k hk => by rw [Nat.le_zero.1 hk, dist_self]; positivity⟩
  have hkm : ∀ k i, i ∈ A k → dist ((u k).1 i) ((u (m i)).1 i) < 1 / (k + 1 : ℝ) := fun k i hi =>
    (hm i).2 k (Nat.le_findGreatest hi.1 hi)
  obtain ⟨C, hC⟩ := (u 0).2
  let v : BoundedSeq M p := ⟨fun i => (u (m i)).1 i, 1 + C, fun i => by
    have h1 := (hm i).2 0 (Nat.zero_le _)
    rw [Nat.cast_zero, zero_add, div_one] at h1
    exact (dist_triangle_left _ _ ((u 0).1 i)).trans (add_le_add h1.le (hC i))⟩
  refine ⟨v, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat)⟩
  exact le_of_tendsto (tendsto_dist (u k) v) ((hA k).mono fun i hi => (hkm k i hi).le)

end BoundedSeq

/-- **The ultralimit** of the pointed spaces `(M i, p i)`. -/
def Ultralimit (M : ℕ → Type w) [∀ i, MetricSpace (M i)] (p : ∀ i, M i) : Type w :=
  SeparationQuotient (BoundedSeq M p)

namespace Ultralimit

variable {M : ℕ → Type w} [∀ i, MetricSpace (M i)] {p : ∀ i, M i}

instance : MetricSpace (Ultralimit M p) :=
  inferInstanceAs (MetricSpace (SeparationQuotient (BoundedSeq M p)))

instance : CompleteSpace (Ultralimit M p) :=
  inferInstanceAs (CompleteSpace (SeparationQuotient (BoundedSeq M p)))

/-- The point of the ultralimit that belongs to a sequence. -/
def mk (a : BoundedSeq M p) : Ultralimit M p := SeparationQuotient.mk a

theorem dist_mk (a b : BoundedSeq M p) : dist (mk a) (mk b) = dist a b := rfl

theorem exists_mk_eq (a : Ultralimit M p) : ∃ b, mk b = a := SeparationQuotient.surjective_mk a

/-- The base point. -/
def base (M : ℕ → Type w) [∀ i, MetricSpace (M i)] (p : ∀ i, M i) : Ultralimit M p :=
  mk (BoundedSeq.base M p)

/-- **The ultralimit of a constant sequence** of proper spaces is the space itself. -/
theorem exists_isometryEquiv_const (X : Type w) [MetricSpace X] [ProperSpace X] (x : X) :
    ∃ e : X ≃ᵢ Ultralimit (fun _ => X) (fun _ => x), e x = base (fun _ => X) fun _ => x := by
  let f : X → Ultralimit (fun _ => X) (fun _ => x) := fun a =>
    mk ⟨fun _ => a, dist a x, fun _ => le_rfl⟩
  have hf : Isometry f := Isometry.of_dist_eq fun a b =>
    tendsto_nhds_unique (BoundedSeq.tendsto_dist _ _) tendsto_const_nhds
  refine ⟨IsometryEquiv.mk (Equiv.ofBijective f ⟨hf.injective, fun a => ?_⟩) hf, rfl⟩
  obtain ⟨⟨b, C, hC⟩, rfl⟩ := exists_mk_eq a
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall x C).ultrafilter_le_nhds
    ((hyperfilter ℕ).map b)
    (le_principal_iff.2 (univ_mem' (f := (hyperfilter ℕ : Filter ℕ)) hC))
  refine ⟨c, dist_eq_zero.1 (tendsto_nhds_unique (BoundedSeq.tendsto_dist _ _) ?_)⟩
  rw [← dist_self c]
  exact tendsto_const_nhds.dist hc

/-- **The ultralimit is proper**, if the number of points of an `ε`-separated set in `ball (p i) R`
is bounded for large `i`. -/
theorem properSpace (hN : ∀ R > 0, ∀ ε > 0, ∃ N : ℕ, ∀ᶠ i in atTop, ∀ s : Finset (M i),
      ↑s ⊆ ball (p i) R → (∀ a ∈ s, ∀ b ∈ s, a ≠ b → ε ≤ dist a b) → s.card ≤ N) :
    ProperSpace (Ultralimit M p) := by
  classical
  refine ProperSpace.of_seq_closedBall (x := base M p) (r := fun n : ℕ => (n : ℝ))
    tendsto_natCast_atTop_atTop (.of_forall fun n => ?_)
  refine isCompact_iff_totallyBounded_isComplete.2 ⟨totallyBounded_iff.2 fun ε hε => ?_,
    isClosed_closedBall.isComplete⟩
  choose τ hτ using fun a : Ultralimit M p => exists_mk_eq a
  obtain ⟨N, hN⟩ := hN (n + 1) (by positivity) (ε / 2) (half_pos hε)
  obtain ⟨s, -, hs⟩ := exists_finset_cover_of_card_le (X := closedBall (base M p) (n : ℝ)) hε
    (N := N) fun s hs => by
      have h1 : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), ∀ a ∈ s, (τ a).1 i ∈ ball (p i) (n + 1) := by
        refine (eventually_all_finset s).2 fun a _ => ?_
        refine (BoundedSeq.tendsto_dist (τ a) (BoundedSeq.base M p)).eventually_lt_const ?_
        rw [← dist_mk, hτ]
        exact (mem_closedBall.1 a.2).trans_lt (lt_add_one _)
      have h2 : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
          ε / 2 < dist ((τ a).1 i) ((τ b).1 i) := by
        refine (eventually_all_finset s).2 fun a ha => (eventually_all_finset s).2 fun b hb => ?_
        by_cases hab : a = b
        · exact .of_forall fun _ h => absurd hab h
        · refine ((BoundedSeq.tendsto_dist (τ a) (τ b)).eventually_const_lt ?_).mono fun _ h _ => h
          rw [← dist_mk, hτ, hτ]
          exact (half_lt_self hε).trans_le (hs a ha b hb hab)
      obtain ⟨i, h1, h2, h3⟩ := (h1.and (h2.and (Nat.hyperfilter_le_atTop hN))).exists
      have hinj : Set.InjOn (fun a : closedBall (base M p) (n : ℝ) => (τ a).1 i) s := by
        intro a ha b hb hab
        by_contra hne
        have := h2 a ha b hb hne
        rw [show (τ a).1 i = (τ b).1 i from hab, dist_self] at this
        linarith
      rw [← Finset.card_image_of_injOn hinj]
      refine h3 _ (fun c hc => ?_) fun c hc d hd hcd => ?_
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
        exact h1 a ha
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hd
        exact (h2 a ha b hb fun h => hcd (by rw [h])).le
  refine ⟨Subtype.val '' (s : Set (closedBall (base M p) (n : ℝ))), s.finite_toSet.image _,
    fun a ha => ?_⟩
  obtain ⟨b, hb, hab⟩ := hs ⟨a, ha⟩
  exact mem_iUnion₂.2 ⟨b, mem_image_of_mem _ hb, hab⟩

/-- **The ultralimit is approximated by the spaces**: for most `i` there is a map from the
ultralimit to `M i` which changes the distances in `closedBall base R` by less than `ε`, and the
image of this ball is `ε`-dense in `ball (p i) R`. -/
theorem eventually_exists_map [ProperSpace (Ultralimit M p)] {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), ∃ h : Ultralimit M p → M i, h (base M p) = p i ∧
      (∀ a ∈ closedBall (base M p) R, ∀ b ∈ closedBall (base M p) R,
        |dist (h a) (h b) - dist a b| < ε) ∧
      ∀ c ∈ ball (p i) R, ∃ a ∈ closedBall (base M p) R, dist (h a) c < ε := by
  classical
  -- representatives, with the constant sequence for the base point
  have hτ : ∀ a : Ultralimit M p, ∃ b, mk b = a ∧ (a = base M p → b = BoundedSeq.base M p) :=
    fun a => by
      by_cases ha : a = base M p
      · exact ⟨BoundedSeq.base M p, ha.symm, fun _ => rfl⟩
      · obtain ⟨b, hb⟩ := exists_mk_eq a
        exact ⟨b, hb, fun h => absurd h ha⟩
  choose τ hτ hτb using hτ
  have hδ : 0 < ε / 4 := by positivity
  -- a finite net
  obtain ⟨S, hSR, hSf, hS⟩ := (isCompact_closedBall (base M p) R).finite_cover_balls hδ
  have hg : ∀ a : Ultralimit M p, ∃ b ∈ insert (base M p) S, (a = base M p → b = base M p) ∧
      (a ∈ closedBall (base M p) R → dist a b < ε / 4) := fun a => by
    by_cases ha : a = base M p
    · exact ⟨base M p, mem_insert _ _, fun _ => rfl, fun _ => by rw [ha, dist_self]; exact hδ⟩
    · by_cases haR : a ∈ closedBall (base M p) R
      · obtain ⟨b, hb, hab⟩ := mem_iUnion₂.1 (hS haR)
        exact ⟨b, mem_insert_of_mem _ hb, fun h => absurd h ha, fun _ => hab⟩
      · exact ⟨base M p, mem_insert _ _, fun h => absurd h ha, fun h => absurd h haR⟩
  choose g hgS hgb hg using hg
  have h1 : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), ∀ s ∈ insert (base M p) S,
      ∀ t ∈ insert (base M p) S, |dist ((τ s).1 i) ((τ t).1 i) - dist s t| < ε / 4 := by
    refine (eventually_all_finite (hSf.insert _)).2 fun s _ =>
      (eventually_all_finite (hSf.insert _)).2 fun t _ => ?_
    have h2 := BoundedSeq.tendsto_dist (τ s) (τ t)
    rw [← dist_mk, hτ, hτ] at h2
    exact Metric.tendsto_nhds.1 h2 _ hδ
  have h2 : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), ∀ c ∈ ball (p i) R, ∃ s ∈ S,
      dist ((τ s).1 i) c < 2 * (ε / 4) := by
    by_contra h3
    rw [← Ultrafilter.eventually_not] at h3
    have h4 : ∀ i, ∃ c, dist c (p i) ≤ R ∧
        ((¬ ∀ c ∈ ball (p i) R, ∃ s ∈ S, dist ((τ s).1 i) c < 2 * (ε / 4)) →
          ∀ s ∈ S, 2 * (ε / 4) ≤ dist ((τ s).1 i) c) := fun i => by
      by_cases h5 : ∀ c ∈ ball (p i) R, ∃ s ∈ S, dist ((τ s).1 i) c < 2 * (ε / 4)
      · exact ⟨p i, by rwa [dist_self], fun h => absurd h5 h⟩
      · have h6 := h5
        push Not at h6
        obtain ⟨c, hc, h6⟩ := h6
        exact ⟨c, (mem_ball.1 hc).le, fun _ => h6⟩
    choose c hcR hc using h4
    let c' : BoundedSeq M p := ⟨c, R, hcR⟩
    have h5 : mk c' ∈ closedBall (base M p) R :=
      le_of_tendsto' (BoundedSeq.tendsto_dist c' (BoundedSeq.base M p)) hcR
    obtain ⟨s, hs, hsc⟩ := mem_iUnion₂.1 (hS h5)
    have h6 := ge_of_tendsto (BoundedSeq.tendsto_dist (τ s) c') (h3.mono fun i hi => hc i hi s hs)
    rw [← dist_mk, hτ, dist_comm] at h6
    rw [mem_ball] at hsc
    linarith
  filter_upwards [h1, h2] with i h1 h2
  refine ⟨fun a => (τ (g a)).1 i, ?_, fun a ha b hb => ?_, fun c hc => ?_⟩
  · simp only [hτb _ (hgb _ rfl)]
    rfl
  · have h3 := abs_lt.1 (h1 _ (hgS a) _ (hgS b))
    have h4 := dist_triangle4 (g a) a b (g b)
    have h5 := dist_triangle4 a (g a) (g b) b
    rw [dist_comm (g a) a] at h4
    rw [dist_comm (g b) b] at h5
    rw [abs_lt]
    constructor <;> linarith [hg a ha, hg b hb, h3.1, h3.2]
  · obtain ⟨s, hs, hsc⟩ := h2 c hc
    refine ⟨s, hSR hs, ?_⟩
    have h3 := (abs_lt.1 (h1 _ (hgS s) s (mem_insert_of_mem _ hs))).2
    have h4 := dist_triangle ((τ (g s)).1 i) ((τ s).1 i) c
    have h5 := hg s (hSR hs)
    rw [dist_comm] at h5
    linarith

end Ultralimit

/-- **Gromov's precompactness theorem for pointed spaces.** Let `(M i, p i)` be pointed metric
spaces, in which an `ε`-separated set in `ball (p i) R` has at most `N(R, ε)` points for large `i`.
Then a subsequence converges to a pointed proper space. -/
theorem exists_subseq_isPointedLimit_of_card_le (M : ℕ → Type w) [∀ i, MetricSpace (M i)]
    (p : ∀ i, M i) (hN : ∀ R > 0, ∀ ε > 0, ∃ N : ℕ, ∀ᶠ i in atTop, ∀ s : Finset (M i),
      ↑s ⊆ ball (p i) R → (∀ a ∈ s, ∀ b ∈ s, a ≠ b → ε ≤ dist a b) → s.card ≤ N) :
    ∃ (X : Type w) (_ : MetricSpace X) (x : X) (φ : ℕ → ℕ) (f : ∀ i, X → M (φ i)),
      StrictMono φ ∧ IsPointedLimit (fun i => M (φ i)) (fun i => p (φ i)) x f := by
  have := Ultralimit.properSpace hN
  have hε : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  obtain ⟨φ, hφ, h⟩ := extraction_forall_of_frequently fun n : ℕ =>
    ((Ultralimit.eventually_exists_map (M := M) (p := p) (R := n + 1) (by positivity)
      (hε n)).frequently).filter_mono Nat.hyperfilter_le_atTop
  choose f hfb hf1 hf2 using h
  refine ⟨Ultralimit M p, inferInstance, Ultralimit.base M p, φ, f, hφ, this, hfb,
    fun R hR ε hε' => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop R,
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (half_pos hε')]
    with n hnR hnε
  have hball : ball (Ultralimit.base M p) R ⊆ closedBall (Ultralimit.base M p) (n + 1) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  refine ⟨fun a ha b hb => (hf1 n a (hball ha) b (hball hb)).trans (by linarith), fun c hc => ?_⟩
  obtain ⟨a, ha, hac⟩ := hf2 n c (ball_subset_ball (by linarith) hc)
  refine ⟨a, ?_, hac.trans (by linarith)⟩
  have h1 := (abs_lt.1 (hf1 n a ha _ (mem_closedBall_self (by positivity)))).1
  have h2 := dist_triangle (f n a) c (p (φ n))
  rw [hfb] at h1
  rw [mem_ball] at hc ⊢
  linarith

end
