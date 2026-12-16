import JSR.LocalInsertion
import JSR.CompressCycle
import JSR.BaseDecimation

/-! # The high coefficients by compression and insertion

Compression removes four sites from the edge period. It preserves the
first five vanishing conditions. Decimation starts the induction when
there is no double four.
-/

namespace JSR.Gap
open Function

variable {x y : Seq} {p q : ℕ} {t : List ℤ}

lemma GapCycle.vanishing (hx : GapCycle x p t) : S x p 1 = 0 ∧ S x p 2 = 0 :=
  (S_one_two_zero_iff hx.pos hx.per).mpr ⟨hx.sep.disjoint,hx.sep.cover⟩

private lemma adjacent (h : Separated x) (ha : AllowedGaps x) {a b i : ℤ}
    (h₁ : GapAt x i a) (h₂ : GapAt x (i+a) b) :
    (a = 2 → b = 3 ∨ b = 4) ∧ (b = 2 → a = 3 ∨ a = 4) := by
  have e₁ := gap_unique (h.gap _ h₁.2.1) h₁
  have e₂ := gap_unique (h.gap _ h₂.2.1) h₂
  have hno := (ha _ h₁.2.1).1
  have hm := step_mem x i
  have hn := step_mem x (i+a)
  rw [nextMark,e₁,e₂] at hno
  omega

private lemma before_two (h : Separated x) (ha : AllowedGaps x)
    {a i : ℤ} (hw : Occurs x ((a::t) ++ [2]) i) :
    leftGap (a::t) = 3 ∨ leftGap (a::t) = 4 := by
  induction t generalizing i a with
  | nil =>
    change Occurs x [a,2] i at hw
    simp only [Occurs] at hw
    exact (adjacent h ha hw.1 hw.2.1).2 rfl
  | cons b t ih =>
    rw [List.cons_append, Occurs] at hw
    simpa only [leftGap,List.getLast?_cons_cons] using ih hw.2

theorem cut_neighbors (hc : Cut t) (hx : GapCycle x p (2::4::t))
    (x3 : S x p 3 = 0) (x4 : S x p 4 = 0) (x5 : S x p 5 = 0) :
    (leftGap t = 3 ∨ leftGap t = 4) ∧ (rightGap t = 3 ∨ rightGap t = 4) := by
  have ha : AllowedGaps x := fun _ hi =>
    allowed_gaps hx.pos hx.per hx.vanishing.1 hx.vanishing.2 x3 x4 x5 hi
  rcases hc with rfl|⟨b,u,rfl⟩
  · exact ⟨Or.inr rfl,Or.inr rfl⟩
  obtain ⟨i,hi⟩ := hx.read
  have he : Occurs x [2] (i+(2::4::2::b::u).sum) := by
    rw [hx.total]
    exact read_periodic hx.per (read_cut (e := 4::2::b::u) hi)
  have hw := read_append hi he
  change Occurs x (2::4::((2::b::u) ++ [2])) i at hw
  rw [Occurs] at hw hi
  rw [Occurs] at hw hi
  refine ⟨before_two hx.sep ha hw.2.2,?_⟩
  simp only [Occurs] at hi
  exact (adjacent hx.sep ha hi.2.2.1 hi.2.2.2.1).1 rfl

/-- The low-order equations can be transported in either direction. -/
theorem low_across_cut (hc : Cut t)
    (hx : GapCycle x p (2::4::t)) (hy : GapCycle y q (2::4::4::t)) :
    (S x p 3 = 0 ∧ S x p 4 = 0 ∧ S x p 5 = 0) ↔
    (S y q 3 = 0 ∧ S y q 4 = 0 ∧ S y q 5 = 0) := by
  obtain ⟨x1,x2⟩ := hx.vanishing
  obtain ⟨y1,y2⟩ := hy.vanishing
  have keep (v : List ℤ) (hv : v ∈ [[2,2],[2,2,2],[3,3],[2,3,2],[4,3,4],[3,4,4],[4,4,3],[4,4,4]]) :
      gapCount y q v = gapCount x p v := by
    have hl : v.length ≤ 4 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hx.counts (hx.short_prefix hc) v hl, hy.counts long_prefix v hl, low_insert t hc v hv]
  have e3 : S y q 3 = S x p 3 := by
    rw [S_three hx.pos hx.per x1 x2,S_three hy.pos hy.per y1 y2,
      keep [2,2] (by decide),keep [2,2,2] (by decide),keep [3,3] (by decide)]
  rw [e3]
  apply and_congr_right
  intro x3
  have y3 := e3.trans x3
  have e4 : S y q 4 = S x p 4 := by
    rw [S_four hx.pos hx.per x1 x2 x3,S_four hy.pos hy.per y1 y2 y3,
      keep [2,2] (by decide),keep [2,3,2] (by decide)]
  rw [e4]
  apply and_congr_right
  intro x4
  rw [S_five hx.pos hx.per x1 x2 x3 x4,S_five hy.pos hy.per y1 y2 y3 (e4.trans x4),
    keep [4,3,4] (by decide),keep [3,4,4] (by decide),keep [4,4,3] (by decide),
    keep [4,4,4] (by decide)]

/-- The insertion identity with the original hypotheses, independent of the
high-order identities it will be used to prove. -/
theorem insert_four_direct (hc : Cut t)
    (hx : GapCycle x p (2::4::t)) (hy : GapCycle y q (2::4::4::t))
    (h3 : S x p 3 = 0) (h4 : S x p 4 = 0) (h5 : S x p 5 = 0) :
    q = p + 4 ∧ S y q 3 = 0 ∧ S y q 4 = 0 ∧ S y q 5 = 0 ∧
    S y q 6 - S x p 6 = -4 * neighborCount t ∧
    (S y q 7 + 4 * S y q 6) - (S x p 7 + 4 * S x p 6) = 8 := by
  obtain ⟨y3,y4,y5⟩ := (low_across_cut hc hx hy).mp ⟨h3,h4,h5⟩
  obtain ⟨ha,hb⟩ := cut_neighbors hc hx h3 h4 h5
  refine ⟨?_,y3,y4,y5,insertion_formula hc hx hy h3 h4 h5 y3 y4 y5 ha hb⟩
  have hp := hx.total
  have hq := hy.total
  simp only [List.sum_cons] at hp hq
  omega

theorem count_change (hc : Cut t)
    (hx : GapCycle x p (2::4::t)) (hy : GapCycle y q (2::4::4::t)) :
    gapCount y q [4,4] - gapCount x p [4,4] = 1 ∧
      gapCount y q [2,4,2,4] + gapCount y q [4,2,4,2] -
      (gapCount x p [2,4,2,4] + gapCount x p [4,2,4,2]) = -neighborCount t := by
  rw [hx.counts (hx.short_prefix hc) _ (by decide), hy.counts long_prefix _ (by decide),
    hx.counts (hx.short_prefix hc) _ (by decide), hy.counts long_prefix _ (by decide),
    hx.counts (hx.short_prefix hc) _ (by decide), hy.counts long_prefix _ (by decide)]
  exact high_insert t hc

/-- Lemma (high) by the insertion proof, allowing arbitrary edge periods. -/
theorem high_by_insertion (hp : 0 < p) (hx : Periodic (pair x 1) (p : ℤ))
    (h1 : S x p 1 = 0) (h2 : S x p 2 = 0) (h3 : S x p 3 = 0)
    (h4 : S x p 4 = 0) (h5 : S x p 5 = 0) :
    S x p 6 = 4 * (gapCount x p [2,4,2,4] + gapCount x p [4,2,4,2]) ∧
    S x p 7 + 4 * S x p 6 = 8 * gapCount x p [4,4] := by
  induction p using Nat.strong_induction_on generalizing x with
  | h p ih =>
    by_cases hz : gapCount x p [4,4] = 0
    · rw [hz, mul_zero]
      exact high_without_double_four hp hx h1 h2 h3 h4 h5 hz
    obtain ⟨u,q,y,hc,he,hy,hx'⟩ := compress_cycle hp hx h1 h2 h3 h4 h5 hz
    obtain ⟨y3,y4,y5⟩ := (low_across_cut hc hy hx').mpr ⟨h3,h4,h5⟩
    obtain ⟨ih6,ih7⟩ := ih q (by omega) hy.pos hy.per hy.vanishing.1 hy.vanishing.2 y3 y4 y5
    obtain ⟨_,_,_,_,d6,d7⟩ := insert_four_direct hc hy hx' y3 y4 y5
    obtain ⟨h44,h24⟩ := count_change hc hy hx'
    constructor
    · linarith only [ih6,d6,h24]
    · linarith only [ih7,d7,h44]

end JSR.Gap
