import JSR.Main
import JSR.GapCut

/-! # Insertion as a consequence of the high-order identities -/

namespace JSR.Gap
open Function Finset
open scoped Classical
noncomputable section

variable {x y : Seq} {p q : ℕ}

/-- Change of both high coefficients under 242 → 2442. Here t is the rest
of the cyclic list after 24, so it either starts with the next two or is
empty. Vanishing in degrees three to five is transported across the cut. -/
theorem insert_four {t : List ℤ} (hc : Cut t)
    (hx : GapCycle x p (2::4::t)) (hy : GapCycle y q (2::4::4::t))
    (h3 : S x p 3 = 0) (h4 : S x p 4 = 0) (h5 : S x p 5 = 0) :
    q = p + 4 ∧ S y q 3 = 0 ∧ S y q 4 = 0 ∧ S y q 5 = 0 ∧
    S y q 6 - S x p 6 = -4 * neighborCount t ∧
    (S y q 7 + 4 * S y q 6) - (S x p 7 + 4 * S x p 6) = 8 := by
  obtain ⟨x1,x2⟩ := (S_one_two_zero_iff hx.pos hx.per).mpr ⟨hx.sep.disjoint,hx.sep.cover⟩
  obtain ⟨y1,y2⟩ := (S_one_two_zero_iff hy.pos hy.per).mpr ⟨hy.sep.disjoint,hy.sep.cover⟩
  have ox : ∀ i, Occurs x (2::4::t) i → Occurs x [2,4,2] i := by
    intro i hi
    rcases hc with rfl | ⟨b,u,rfl⟩
    · have h := read_periodic hx.per hi
      rw [← hx.total] at h
      exact read_append (e := [2]) hi (read_cut (e := [4]) h)
    · exact read_cut (e := b::u) hi
  have oy : ∀ i, Occurs y (2::4::4::t) i → Occurs y [2,4,4] i :=
    fun _ hi => read_cut (e := t) hi
  have keep (v : List ℤ) (hv : v ∈ [[2,2],[2,2,2],[3,3],[2,3,2],[4,3,4],[3,4,4],[4,4,3],[4,4,4]]) :
      gapCount y q v = gapCount x p v := by
    have hl : v.length ≤ 4 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [hx.counts ox v hl, hy.counts oy v hl, low_insert t hc v hv]
  have y3 : S y q 3 = 0 := by
    rw [S_three hx.pos hx.per x1 x2] at h3
    rw [S_three hy.pos hy.per y1 y2, keep [2,2] (by decide), keep [2,2,2] (by decide),
      keep [3,3] (by decide), h3]
  have y4 : S y q 4 = 0 := by
    rw [S_four hx.pos hx.per x1 x2 h3] at h4
    rw [S_four hy.pos hy.per y1 y2 y3, keep [2,2] (by decide), keep [2,3,2] (by decide), h4]
  have y5 : S y q 5 = 0 := by
    rw [S_five hx.pos hx.per x1 x2 h3 h4] at h5
    rw [S_five hy.pos hy.per y1 y2 y3 y4, keep [4,3,4] (by decide), keep [3,4,4] (by decide),
      keep [4,4,3] (by decide), keep [4,4,4] (by decide), h5]
  have hq : q = p+4 := by
    have hp := hx.total
    have hq := hy.total
    simp only [List.sum_cons] at hp hq
    omega
  obtain ⟨x6,x7⟩ := high hx.pos hx.per x1 x2 h3 h4 h5
  obtain ⟨y6,y7⟩ := high hy.pos hy.per y1 y2 y3 y4 y5
  refine ⟨hq,y3,y4,y5,?_,?_⟩
  · rw [y6,x6,hx.counts ox _ (by decide),hx.counts ox _ (by decide),
      hy.counts oy _ (by decide),hy.counts oy _ (by decide)]
    linarith only [(high_insert t hc).2]
  · rw [y7,x7,hx.counts ox _ (by decide),hy.counts oy _ (by decide)]
    linarith only [(high_insert t hc).1]

end
end JSR.Gap
