import JSR.GapCut
import JSR.HighCounts
import JSR.HighCoeff

/-! # Period sums across an insertion

Each term reads four gaps from a mark. Once the first five coefficients
vanish, the fifth gap ends beyond every support in the high rows. The
three additional letters after a cut are read in the periodic extension.
-/

noncomputable section
namespace JSR.Gap
open Finset Function
open scoped Classical

abbrev FourWeight := ℤ → ℤ → ℤ → ℤ → ℚ

variable {x y : Seq} {p q : ℕ} {i : ℤ} {w e : List ℤ}

def atFour (F : FourWeight) (x : Seq) (i : ℤ) : ℚ :=
  F (step x i) (step x (nextMark x i))
    (step x (nextMark x (nextMark x i)))
    (step x (nextMark x (nextMark x (nextMark x i))))

def windowValue (F : FourWeight) (a : ℤ) (l : List ℤ) : ℚ :=
  F a (l[0]?.getD 0) (l[1]?.getD 0) (l[2]?.getD 0)

def windows (F : FourWeight) : List ℤ → List ℤ → ℚ
  | [], _ => 0
  | a :: v, u => windowValue F a (v ++ u) + windows F v u

private lemma read_window (h : Separated x) (F : FourWeight) {a : ℤ}
    (hw : Occurs x (a :: w) i) (hl : 3 ≤ w.length) :
    atFour F x i = windowValue F a w := by
  match w with
  | b :: c :: d :: w =>
    simp only [Occurs] at hw
    have eq {j r : ℤ} (hr : GapAt x j r) : step x j = r :=
      gap_unique (h.gap j hr.2.1) hr
    simp only [atFour, nextMark, eq hw.1, eq hw.2.1, eq hw.2.2.1, eq hw.2.2.2.1]
    rfl
  | [] | [_] | [_,_] => simp at hl

private theorem read_windows (h : Separated x) (F : FourWeight)
    (hw : Occurs x (w ++ e) i) (ht : w.sum = p) (hl : 3 ≤ e.length) :
    (∑ k ∈ range p, if Mark x (i + k) then atFour F x (i + k) else 0) =
      windows F w e := by
  induction w generalizing i p with
  | nil =>
    simp only [List.sum_nil, eq_comm, Nat.cast_eq_zero] at ht
    simp [ht, windows]
  | cons a w ih =>
    rw [List.cons_append] at hw
    have hh := read_window h F hw (by simp; omega)
    rw [Occurs] at hw
    have ha := hw.1.1
    have hn := read_nonneg (read_cut hw.2)
    rw [List.sum_cons] at ht
    have hrem : w.sum = ((p-a.toNat : ℕ) : ℤ) := by omega
    have hi := ih hw.2 hrem
    rw [show p = a.toNat + (p-a.toNat) by omega, sum_range_add, windows]
    simp only [Nat.cast_add, Int.toNat_of_nonneg ha.le, ← add_assoc, hi]
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simpa only [Nat.cast_zero, add_zero, ite_eq_left hw.1.2.1] using
        congrArg (· + windows F w e) hh
    · intro k hk hk'
      rw [mem_range] at hk
      exact ite_eq_right (hw.1.2.2.2 _ (by omega) (by omega))

theorem GapCycle.windows_eq (h : GapCycle x p w) (he : ∀ i, Occurs x w i → Occurs x e i)
    (hl : 3 ≤ e.length) (F : FourWeight) :
    marked x p (atFour F x) = windows F w e := by
  obtain ⟨i,hi⟩ := h.read
  have hp : Periodic (fun k => if Mark x k then atFour F x k else 0) (p : ℤ) := by
    have hn (k : ℤ) : nextMark x (k+p) = nextMark x k + p := by
      rw [nextMark, nextMark, periodic_step h.per k, add_right_comm]
    intro k
    simp only [atFour, periodic_mark h.per k, hn, periodic_step h.per _]
  have hwe := read_append hi (show Occurs x e (i+w.sum) by
    rw [h.total]; exact read_periodic h.per (he _ hi))
  rw [marked, ← block_shift hp i, block]
  simpa only [add_comm _ i] using read_windows h.sep F hwe h.total hl

/-- All but the last window starting in the common tail see at most the
first two letters after the cut. -/
private lemma tail_change (F : FourWeight) (a : ℤ) (u : List ℤ) :
    windows F (a :: u) [2,4,4] - windows F (a :: u) [2,4,2] =
    F (leftGap (a :: u)) 2 4 4 - F (leftGap (a :: u)) 2 4 2 := by
  induction u generalizing a with
  | nil => simp [windows, windowValue, leftGap]
  | cons b u ih =>
    have he : windowValue F a ((b::u) ++ [2,4,4]) =
        windowValue F a ((b::u) ++ [2,4,2]) := by
      cases u with
      | nil => rfl
      | cons c v => cases v <;> rfl
    conv_lhs => rhs; rw [windows]
    rw [windows, he, add_sub_add_left_eq_sub, ih]
    simp only [leftGap, List.getLast?_cons_cons]

def leftChange (F : FourWeight) (a : ℤ) := F a 2 4 4 - F a 2 4 2

def rightChange (F : FourWeight) (b : ℤ) := F 4 4 2 b - F 2 4 2 b

/-- The change splits into a constant, a left contribution and a right
contribution, even when both neighbors are copies of the same gap. -/
theorem windows_change (F : FourWeight) {t : List ℤ} (hc : Cut t) :
    windows F (2::4::4::t) [2,4,4] - windows F (2::4::t) [2,4,2] =
      F 2 4 4 2 + leftChange F (leftGap t) + rightChange F (rightGap t) := by
  rcases hc with rfl | ⟨b,u,rfl⟩
  · simp [windows, windowValue, leftGap, rightGap, leftChange, rightChange]
    ring
  · have tail := tail_change F 2 (b::u)
    let t : List ℤ := 2::b::u
    have hw : windowValue F 4 (t ++ [2,4,4]) = windowValue F 4 (t ++ [2,4,2]) := by
      cases u <;> rfl
    change F 2 4 4 2 + (F 4 4 2 b + (windowValue F 4 (t ++ [2,4,4]) +
        windows F t [2,4,4])) - (F 2 4 2 b + (windowValue F 4 (t ++ [2,4,2]) +
        windows F t [2,4,2])) = F 2 4 4 2 + (F (leftGap t) 2 4 4 -
        F (leftGap t) 2 4 2) + (F 4 4 2 b - F 2 4 2 b)
    rw [hw]
    unfold t
    linarith only [tail]

def sixWeight : FourWeight := fun a b c d =>
  (weightSix a (modelEdge a b c d) : ℚ) / 6

def qWeight : FourWeight := fun a b c d =>
  (weightSeven a (modelEdge a b c d) : ℚ) / 7 + 4 * sixWeight a b c d

def highQ (x : Seq) (p : ℕ) : ℚ := S x p 7 + 4 * S x p 6

theorem GapCycle.high_windows (h : GapCycle x p w)
    (he : ∀ i, Occurs x w i → Occurs x e i) (hl : 3 ≤ e.length)
    (h3 : S x p 3 = 0) (h4 : S x p 4 = 0) (h5 : S x p 5 = 0) :
    S x p 6 = windows sixWeight w e ∧ highQ x p = windows qWeight w e := by
  obtain ⟨h1,h2⟩ := (S_one_two_zero_iff h.pos h.per).mpr ⟨h.sep.disjoint,h.sep.cover⟩
  have ha := fun j (hj : Mark x j) => allowed_gaps h.pos h.per h1 h2 h3 h4 h5 hj
  have hs (i : ℤ) (hi : Mark x i) :
      (weightSix (step x i) (edges x i) : ℚ) = 6 * atFour sixWeight x i ∧
      (weightSeven (step x i) (edges x i) : ℚ) =
        7 * (atFour qWeight x i - 4 * atFour sixWeight x i) := by
    obtain ⟨h6,h7⟩ := local_high (step x i) (edges_model h.sep hi ha)
    rw [h6,h7]
    simp only [atFour, qWeight, sixWeight]
    constructor <;> ring
  have h6 := rowSix_marked h.per h.sep
  have h7 := rowSeven_marked h.per h.sep
  rw [marked_congr (p := p) (fun i hi => (hs i hi).1), marked_mul, h.windows_eq he hl] at h6
  rw [marked_congr (p := p) (fun i hi => (hs i hi).2), marked_mul, marked_sub,
    marked_mul, h.windows_eq he hl, h.windows_eq he hl] at h7
  unfold highQ
  rw [S_six_R h.per, S_seven_R h.per]
  constructor <;> linarith only [h6,h7]

end JSR.Gap
