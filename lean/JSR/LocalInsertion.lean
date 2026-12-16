import JSR.CyclicWeights
import JSR.Reflection
import JSR.ShortDecimation
import JSR.OrbitTrace244

/-! # Determination of the change under 242 → 2442

Only the long supports see either neighbor. Subtracting the corresponding
term at neighbor 4 cancels the constant part of each first-mark weight.
The remaining constant is fixed by the two short cycles.
-/

noncomputable section
namespace JSR.Gap

open Finset Function

variable {x y : Seq} {p q : ℕ} {t : List ℤ}

def JQ (s : ℤ) (w : Finset ℤ) : ℚ := J7 s w + 4 * J6 s w

set_option maxHeartbeats 1600000 in
theorem left_deviation (a : ℤ) (ha : a = 3 ∨ a = 4) :
    let w : Finset ℤ := {a,a+2,a+6}
    leftChange sixWeight a - leftChange sixWeight 4 =
      J6 (a+10) w - J6 (a+8) w - 8 ∧
    leftChange qWeight a - leftChange qWeight 4 =
      JQ (a+10) w - JQ (a+8) w - 8 := by
  intro w
  have h := long_supports (a+10) (by omega) w
  have h' := long_supports (a+8) (by omega) w
  unfold JQ
  rw [h.2,h'.2,h.1,h'.1]
  unfold w
  rcases ha with rfl|rfl <;> decide +kernel

set_option maxHeartbeats 1600000 in
theorem right_deviation (b : ℤ) (hb : b = 3 ∨ b = 4) :
    rightChange sixWeight b - rightChange sixWeight 4 =
      J6 (b+10) {4,8,10} - J6 (b+8) {2,6,8} - 8 ∧
    rightChange qWeight b - rightChange qWeight 4 =
      JQ (b+10) {4,8,10} - JQ (b+8) {2,6,8} - 8 := by
  have h := long_supports (b+10) (by omega) {4,8,10}
  have h' := long_supports (b+8) (by omega) {2,6,8}
  unfold JQ
  rw [h.2,h'.2,h.1,h'.1]
  rcases hb with rfl|rfl <;> decide +kernel

private lemma left_value (a : ℤ) (ha : a = 3 ∨ a = 4) :
    leftChange sixWeight a - leftChange sixWeight 4 = (if a = 4 then 8 else 12) - 8 ∧
    leftChange qWeight a - leftChange qWeight 4 = 0 := by
  obtain ⟨hs,hq⟩ := left_deviation a ha
  have h := long_supports (a+10) (by omega) {a,a+2,a+6}
  have h' := long_supports (a+8) (by omega) {a,a+2,a+6}
  rw [hs,hq,JQ,JQ,h.2,h'.2,h.1,h'.1,(neighbor_left a ha).1,(neighbor_left a ha).2]
  simp

private lemma right_value (b : ℤ) (hb : b = 3 ∨ b = 4) :
    rightChange sixWeight b - rightChange sixWeight 4 = (if b = 4 then 8 else 12) - 8 ∧
    rightChange qWeight b - rightChange qWeight 4 = 0 := by
  have h := long_supports (b+10) (by omega) {4,8,10}
  have h' := long_supports (b+8) (by omega) {2,6,8}
  rw [(right_deviation b hb).1,(right_deviation b hb).2,JQ,JQ,h.2,h'.2,h.1,h'.1,
    (neighbor_right b hb).1,(neighbor_right b hb).2]
  simp

lemma GapCycle.short_prefix (hc : Cut t) (hx : GapCycle x p (2::4::t)) :
    ∀ i, Occurs x (2::4::t) i → Occurs x [2,4,2] i := by
  intro i hi
  rcases hc with rfl | ⟨b,u,rfl⟩
  · have h := read_periodic hx.per hi
    rw [← hx.total] at h
    exact read_append (e := [2]) hi (read_cut (e := [4]) h)
  · exact read_cut (e := b::u) hi

lemma long_prefix : ∀ i, Occurs y (2::4::4::t) i → Occurs y [2,4,4] i :=
  fun _ hi => read_cut (e := t) hi

/-- δS₆ and δQ before evaluating the two neighboring terms. -/
theorem insertion_changes (hc : Cut t)
    (hx : GapCycle x p (2::4::t)) (hy : GapCycle y q (2::4::4::t))
    (x3 : S x p 3 = 0) (x4 : S x p 4 = 0) (x5 : S x p 5 = 0)
    (y3 : S y q 3 = 0) (y4 : S y q 4 = 0) (y5 : S y q 5 = 0) :
    S y q 6 - S x p 6 = sixWeight 2 4 4 2 + leftChange sixWeight (leftGap t) +
        rightChange sixWeight (rightGap t) ∧
    highQ y q - highQ x p = qWeight 2 4 4 2 + leftChange qWeight (leftGap t) +
        rightChange qWeight (rightGap t) := by
  obtain ⟨x6,xq⟩ := hx.high_windows (hx.short_prefix hc) (by decide) x3 x4 x5
  obtain ⟨y6,yq⟩ := hy.high_windows long_prefix (by decide) y3 y4 y5
  rw [x6,y6,xq,yq]
  exact ⟨windows_change _ hc, windows_change _ hc⟩

theorem insertion_constants :
    sixWeight 2 4 4 2 + leftChange sixWeight 4 + rightChange sixWeight 4 = -8 ∧
    qWeight 2 4 4 2 + leftChange qWeight 4 + rightChange qWeight 4 = 8 := by
  obtain ⟨x1,x2,x3,x4,x5,x6,x7⟩ := coeff_word24_decimation
  obtain ⟨y1,y2,y3,y4,y5,y6,y7⟩ := coeff_word244_trace
  have hx : GapCycle word24 6 [2,4] :=
    ⟨by decide, periodic_edges periodic_word24, rfl, ⟨0,gaps_word24⟩,
      separated (by decide) (periodic_edges periodic_word24) ⟨x1,x2⟩⟩
  have hy : GapCycle word244 10 [2,4,4] :=
    ⟨by decide, antiperiodic_edges antiperiodic_word244, rfl, ⟨0,gaps_word244⟩,
      separated (by decide) (antiperiodic_edges antiperiodic_word244) ⟨y1,y2⟩⟩
  obtain ⟨hs,hq⟩ := insertion_changes (t := []) (.inl rfl) hx hy x3 x4 x5 y3 y4 y5
  refine ⟨hs.symm.trans ?_, hq.symm.trans ?_⟩
  · norm_num [x6,y6]
  · norm_num [highQ,x6,x7,y6,y7]

/-- Insertion with two specified neighbors, using only raw period sums. -/
theorem insertion_formula (hc : Cut t)
    (hx : GapCycle x p (2::4::t)) (hy : GapCycle y q (2::4::4::t))
    (x3 : S x p 3 = 0) (x4 : S x p 4 = 0) (x5 : S x p 5 = 0)
    (y3 : S y q 3 = 0) (y4 : S y q 4 = 0) (y5 : S y q 5 = 0)
    (ha : leftGap t = 3 ∨ leftGap t = 4) (hb : rightGap t = 3 ∨ rightGap t = 4) :
    S y q 6 - S x p 6 = -4 * neighborCount t ∧ highQ y q - highQ x p = 8 := by
  obtain ⟨hs,hq⟩ := insertion_changes hc hx hy x3 x4 x5 y3 y4 y5
  obtain ⟨h₁,h₂⟩ := left_value _ ha
  obtain ⟨h₃,h₄⟩ := right_value _ hb
  obtain ⟨h₅,h₆⟩ := insertion_constants
  constructor
  · unfold neighborCount
    split_ifs at h₁ h₃ ⊢ <;> linarith only [hs,h₁,h₃,h₅]
  · linarith only [hq,h₂,h₄,h₆]

end JSR.Gap
