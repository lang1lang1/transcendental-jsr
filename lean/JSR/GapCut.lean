import JSR.Fifth

/-! # Inserting a four in a cyclic list of gaps

A period of edges can be shorter than the sign period. The three extra
gaps used for reading across a cut are taken from the same periodic
sequence, including when there are only two gaps in the entire period.
-/

namespace JSR.Gap
open Function Finset
open scoped Classical
noncomputable section

variable {x y : Seq} {p q : ℕ} {i : ℤ} {w e : List ℤ}

structure GapCycle (x : Seq) (p : ℕ) (w : List ℤ) : Prop where
  pos : 0 < p
  per : Periodic (pair x 1) (p : ℤ)
  total : w.sum = p
  read : ∃ i, Occurs x w i
  sep : Separated x

def hit : List ℤ → List ℤ → ℚ
  | [], _ => 1
  | _ :: _, [] => 0
  | a :: v, b :: t => if b = a then hit v t else 0

def tally (v : List ℤ) : List ℤ → List ℤ → ℚ
  | [], _ => 0
  | a :: t, e => hit v (a :: (t ++ e)) + tally v t e

private lemma read_hit (h : Separated x) (hw : Occurs x w i)
    (v : List ℤ) (hl : v.length ≤ w.length) : indicator x v i = hit v w := by
  induction v generalizing w i with
  | nil => rfl
  | cons a v ih =>
    cases w with
    | nil => simp at hl
    | cons b w =>
      rw [Occurs] at hw
      rw [indicator, nextMark, gap_unique (h.gap _ hw.1.2.1) hw.1, hit, ih hw.2 (by simpa using hl)]

lemma read_nonneg (hw : Occurs x w i) : 0 ≤ w.sum := by
  induction w generalizing i with
  | nil => simp
  | cons a w ih =>
    rw [Occurs] at hw
    exact add_nonneg hw.1.1.le (ih hw.2)

lemma read_append (hw : Occurs x w i) (he : Occurs x e (i+w.sum)) :
    Occurs x (w++e) i := by
  induction w generalizing i with
  | nil => simpa using he
  | cons a w ih =>
    rw [Occurs] at hw
    exact ⟨hw.1, ih hw.2 (by simpa only [List.sum_cons, add_assoc] using he)⟩

lemma read_cut (hw : Occurs x (w++e) i) : Occurs x w i := by
  induction w generalizing i with
  | nil => exact occurs_mark hw
  | cons a w ih =>
    rw [List.cons_append, Occurs] at hw
    exact ⟨hw.1, ih hw.2⟩

lemma read_periodic (hp : Periodic (pair x 1) (p : ℤ)) (hw : Occurs x w i) :
    Occurs x w (i+p) := by
  induction w generalizing i with
  | nil => simpa only [Occurs, periodic_mark hp _] using hw
  | cons a w ih =>
    rw [Occurs] at hw ⊢
    rw [add_right_comm i (p : ℤ) a]
    refine ⟨?_, ih hw.2⟩
    simpa only [GapAt, add_right_comm i (p : ℤ), periodic_mark hp _] using hw.1

private lemma read_tally (h : Separated x) (hw : Occurs x (w++e) i) (ht : w.sum = p)
    (v : List ℤ) (hl : v.length ≤ e.length + 1) :
    (∑ k ∈ range p, if Mark x (i + k) then indicator x v (i + k) else 0) = tally v w e := by
  induction w generalizing i p with
  | nil =>
    simp only [List.sum_nil, eq_comm, Nat.cast_eq_zero] at ht
    simp [ht, tally]
  | cons a w ih =>
    have hh := read_hit h hw v (by simp; omega)
    rw [List.cons_append, Occurs] at hw
    have ha := hw.1.1
    have hn := read_nonneg (read_cut hw.2)
    rw [List.sum_cons] at ht
    have hrem : w.sum = ((p-a.toNat : ℕ) : ℤ) := by omega
    have hi := ih hw.2 hrem
    rw [show p = a.toNat + (p-a.toNat) by omega, sum_range_add, tally]
    simp only [Nat.cast_add, Int.toNat_of_nonneg ha.le, ← add_assoc, hi]
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simpa only [Nat.cast_zero, add_zero, ite_eq_left hw.1.2.1, List.cons_append] using
        congrArg (· + tally v w e) hh
    · intro k hk hk'
      rw [mem_range] at hk
      exact ite_eq_right (hw.1.2.2.2 _ (by omega) (by omega))

lemma GapCycle.counts (h : GapCycle x p w) (he : ∀ i, Occurs x w i → Occurs x e i)
    (v : List ℤ) (hl : v.length ≤ e.length + 1) :
    gapCount x p v = tally v w e := by
  obtain ⟨i,hi⟩ := h.read
  have hp : Periodic (fun k => if Mark x k then indicator x v k else 0) (p : ℤ) := by
    intro k
    simp only [periodic_mark h.per k, periodic_indicator h.per v k]
  have hwe := read_append hi (show Occurs x e (i+w.sum) by
    rw [h.total]; exact read_periodic h.per (he _ hi))
  rw [gapCount, marked, ← block_shift hp i, block]
  simpa only [add_comm _ i] using read_tally h.sep hwe h.total v hl


private lemma tally_small (v t : List ℤ) (hv : v.length ≤ 3) :
    tally v t [2,4,4] = tally v t [2,4,2] := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [tally, tally, ih]
    congr 1
    cases t with
    | nil =>
      match v with
      | [] | [_] | [_,_] | [_,_,_] => rfl
      | _ :: _ :: _ :: _ :: _ => simp at hv; omega
    | cons b t =>
      cases t <;>
        match v with
        | [] | [_] | [_,_] | [_,_,_] => rfl
        | _ :: _ :: _ :: _ :: _ => simp at hv; omega

/-- Left neighbor of the cut, with the cyclic convention for the word 24. -/
def leftGap (t : List ℤ) : ℤ := t.getLast?.getD 4

/-- Right neighbor of the second two in 242. -/
def rightGap (t : List ℤ) : ℤ := t[1]?.getD 4

private lemma tally_long (t : List ℤ) :
    tally [2,4,2,4] t [2,4,4] = tally [2,4,2,4] t [2,4,2] ∧
    tally [4,2,4,2] t [2,4,4] + (if t.getLast? = some 4 then 1 else 0) =
      tally [4,2,4,2] t [2,4,2] := by
  induction t with
  | nil => simp [tally]
  | cons a t ih =>
    cases t with
    | nil => simp [hit, tally]
    | cons b t =>
      have stepT (v e : List ℤ) : tally v (a::b::t) e =
          hit v (a::b::(t++e)) + tally v (b::t) e := rfl
      simp only [stepT, List.getLast?_cons_cons, add_assoc, ih.1, ih.2]
      cases t with
      | nil => exact ⟨rfl,rfl⟩
      | cons c t => cases t <;> exact ⟨rfl,rfl⟩

def Cut (t : List ℤ) : Prop := t = [] ∨ ∃ b u, t = 2 :: b :: u

lemma low_insert (t : List ℤ) (hc : Cut t) (v : List ℤ)
    (hv : v ∈ [[2,2],[2,2,2],[3,3],[2,3,2],[4,3,4],[3,4,4],[4,4,3],[4,4,4]]) :
    tally v (2::4::4::t) [2,4,4] = tally v (2::4::t) [2,4,2] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  have hl : v.length ≤ 3 := by
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rw [tally,tally,tally,tally_small v t hl,tally,tally]
  rcases hc with rfl | ⟨b,u,rfl⟩ <;>
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [hit]

def neighborCount (t : List ℤ) : ℚ :=
  (if leftGap t = 4 then 1 else 0) + (if rightGap t = 4 then 1 else 0)

lemma high_insert (t : List ℤ) (hc : Cut t) :
    tally [4,4] (2::4::4::t) [2,4,4] - tally [4,4] (2::4::t) [2,4,2] = 1 ∧
    tally [2,4,2,4] (2::4::4::t) [2,4,4] + tally [4,2,4,2] (2::4::4::t) [2,4,4] -
      (tally [2,4,2,4] (2::4::t) [2,4,2] + tally [4,2,4,2] (2::4::t) [2,4,2]) =
      -neighborCount t := by
  obtain ⟨ha,hb⟩ := tally_long t
  have hd := tally_small [4,4] t (by decide)
  have hnew (v : List ℤ) : tally v (2::4::4::t) [2,4,4] =
      hit v (2::4::4::(t++[2,4,4])) + (hit v (4::4::(t++[2,4,4])) +
        (hit v (4::(t++[2,4,4])) + tally v t [2,4,4])) := rfl
  have hold (v : List ℤ) : tally v (2::4::t) [2,4,2] =
      hit v (2::4::(t++[2,4,2])) + (hit v (4::(t++[2,4,2])) + tally v t [2,4,2]) := rfl
  simp only [hnew, hold, hd, ha, ← hb, neighborCount]
  rcases hc with rfl | ⟨b,u,rfl⟩
  · norm_num [hit,leftGap,rightGap,tally]
  · have hlast : leftGap (2::b::u) = 4 ↔ ((2:ℤ)::b::u).getLast? = some 4 := by
      simp [leftGap, List.getLast?_eq_getLast_of_ne_nil]
    have hr : rightGap (2::b::u) = b := rfl
    have he : hit [2] (u++[2,4,4]) = hit [2] (u++[2,4,2]) := by cases u <;> rfl
    norm_num [hit, hlast, hr, he]
    split_ifs <;> ring

end
end JSR.Gap
