import JSR.Fourth
import JSR.Quintic

/-! # The fifth gap identity -/

noncomputable section

namespace JSR.Gap

open Function
open scoped Classical

variable {x : Seq} {p : ℕ}

def doubleTail (x : Seq) (j d e i : ℤ) : ℚ :=
  tailPair x j i * (tailPair x d i * tailPair x e i)

lemma split_step (hx : Periodic (pair x 1) (p : ℤ)) (j k d : ℤ) :
    splitSum x p (j + 1) k (d + 1) =
      2 * marked x p (doubleTail x j d (d + k)) - splitSum x p j k d := by
  have h : Periodic (splitPair x j k d) (p : ℤ) :=
    (periodic_pair hx j).mul ((periodic_pair hx k).add_const d)
  have he := peel hx (h.add_const 1) 0
  simp only [sub_zero, add_zero, block_shift_one h] at he
  have hs (i : ℤ) : pair x 1 i * splitPair x j k d (i + 1) = splitPair x (j + 1) k (d + 1) i := by
    rw [splitPair, ← mul_assoc, pair_chain, splitPair, add_comm (1 : ℤ) j,
      show i + 1 + d = i + (d + 1) by ring]
  have ht (i : ℤ) : splitPair x j k d (i + 1) = doubleTail x j d (d + k) i := by
    rw [splitPair, doubleTail, ← tail_product x d k, show i + 1 + d = i + (d + 1) by ring]
    rfl
  simp_rw [hs, ht] at he
  exact he

lemma split_zero (hx : Periodic (pair x 1) (p : ℤ)) (k d : ℤ) :
    splitSum x p 0 k d = R x p k := by
  have h (i : ℤ) : splitPair x 0 k d i = pair x k (i + d) := by simp [splitPair, pair]
  unfold splitSum R
  rw [funext h, block_shift (periodic_pair hx k) d]

def quinticWeight (x : Seq) (i : ℤ) : ℚ :=
  106 + 30 * tailPair x 2 i - 2 * tailPair x 3 i + 6 * tailPair x 4 i +
    10 * tailPair x 5 i + 4 * tailPair x 6 i + 2 * tailPair x 7 i -
    2 * tailPair x 8 i + 2 * tailPair x 9 i +
    8 * doubleTail x 0 1 3 i + 8 * doubleTail x 1 2 3 i - 8 * doubleTail x 0 1 2 i +
    4 * doubleTail x 1 3 7 i - 4 * doubleTail x 0 2 6 i + 4 * doubleTail x 3 5 7 i -
    4 * doubleTail x 2 4 6 i + 4 * doubleTail x 1 3 5 i - 4 * doubleTail x 0 2 4 i

lemma S_five_marked (hx : Periodic (pair x 1) (p : ℤ)) (h : Separated x) :
    S x p 5 = -40 * p + marked x p (quinticWeight x) := by
  have h0 : R x p 0 = p := by simp [R, block, pair]
  have hu : marked x p (tailPair x 0) = marked x p (fun _ => 1) :=
    marked_congr (fun i _ => tail_zero x i)
  have hv : marked x p (tailPair x 1) = -1 * marked x p (fun _ => 1) := by
    rw [← marked_mul]
    apply marked_congr
    intro i hi
    rw [tail_one h hi, mul_one]
  have hw : marked x p (fun _ => 106) = 106 * marked x p (fun _ => 1) := by
    rw [← marked_mul]
    simp
  have hstep (n : ℤ) := R_step hx n
  have h1 := hstep 0
  have h2 := hstep 1
  have h3 := hstep 2
  have h4 := hstep 3
  have h5 := hstep 4
  have h6 := hstep 5
  have h7 := hstep 6
  have h8 := hstep 7
  have h9 := hstep 8
  have h10 := hstep 9
  have t1 := split_step hx 0 2 1
  have t2 := split_step hx 1 1 2
  have t3 := split_step hx 0 1 1
  have t4 := split_step hx 1 4 3
  have t5 := split_step hx 0 4 2
  have t6 := split_step hx 3 2 5
  have t7 := split_step hx 2 2 4
  have t8 := split_step hx 1 2 3
  have t9 := split_step hx 0 2 2
  norm_num [h0, hu, hv] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  norm_num [split_zero hx] at t1 t2 t3 t4 t5 t6 t7 t8 t9
  rw [S_five_R hx]
  unfold quinticWeight
  simp only [marked_add, marked_sub, marked_mul, hw]
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, t1, t2, t3, t4, t5, t6, t7, t8, t9]

lemma tail_eight (h : Separated x) {i : ℤ} (hi : Mark x i) :
    tailPair x 8 i =
      if step x i = 2 then -tailPair x 6 (nextMark x i) else
        if step x i = 3 then tailPair x 5 (nextMark x i) else -tailPair x 4 (nextMark x i) := by
  rcases step_mem x i with e | e | e
  · rw [show (8 : ℤ) = 2 + 6 by decide, tail_split, tail_two h hi]
    norm_num [nextMark, e]
  · rw [show (8 : ℤ) = 3 + 5 by decide, tail_split, tail_three h hi]
    norm_num [nextMark, e]
  · rw [show (8 : ℤ) = 4 + 4 by decide, tail_split, tail_four h hi]
    norm_num [nextMark, e]

lemma tail_nine (h : Separated x) {i : ℤ} (hi : Mark x i) :
    tailPair x 9 i =
      if step x i = 2 then -tailPair x 7 (nextMark x i) else
        if step x i = 3 then tailPair x 6 (nextMark x i) else -tailPair x 5 (nextMark x i) := by
  rcases step_mem x i with e | e | e
  · rw [show (9 : ℤ) = 2 + 7 by decide, tail_split, tail_two h hi]
    norm_num [nextMark, e]
  · rw [show (9 : ℤ) = 3 + 6 by decide, tail_split, tail_three h hi]
    norm_num [nextMark, e]
  · rw [show (9 : ℤ) = 4 + 5 by decide, tail_split, tail_four h hi]
    norm_num [nextMark, e]

lemma quartic_zero (hp : 0 < p) (hx : Periodic (pair x 1) (p : ℤ))
    (h1 : S x p 1 = 0) (h2 : S x p 2 = 0) (h3 : S x p 3 = 0) (h4 : S x p 4 = 0)
    {i : ℤ} (hi : Mark x i) :
    ¬ (step x i = 2 ∧ step x (nextMark x i) = 2) ∧
      ¬ (step x i = 2 ∧ step x (nextMark x i) = 3 ∧ step x (nextMark x (nextMark x i)) = 2) := by
  let f := fun a => 8 * indicator x [2, 2] a + 4 * indicator x [2, 3, 2] a
  have hf : Periodic f (p : ℤ) := by
    intro a
    simp only [f, periodic_indicator hx _ a]
  have hn (a : ℤ) : 0 ≤ f a := by
    unfold f
    rcases indicator_mem x [2, 2] a with e | e <;>
      rcases indicator_mem x [2, 3, 2] a with e' | e' <;> norm_num [e, e']
  have hz : marked x p f = 0 := by
    simp only [f, marked_add, marked_mul]
    rw [S_four hp hx h1 h2 h3] at h4
    exact h4
  have he := marked_zero hp hx hf hn hz hi
  simp only [f, indicator] at he
  split_ifs at he <;> norm_num at he <;> tauto

/-- Amount transferred across the boundary between two successive gaps. -/
def transfer (x : Seq) (i : ℤ) : ℚ :=
  -24 * indicator x [2, 3] i - 20 * indicator x [2, 4] i -
    12 * indicator x [3, 2] i - 4 * indicator x [3, 4] i -
    8 * indicator x [4, 2] i - 4 * indicator x [4, 3] i

set_option maxHeartbeats 1600000 in
lemma quinticWeight_eq (h : Separated x) {i : ℤ} (hi : Mark x i)
    (h33 : ¬ (step x i = 3 ∧ step x (nextMark x i) = 3))
    (h33' : ¬ (step x (nextMark x i) = 3 ∧ step x (nextMark x (nextMark x i)) = 3))
    (h22 : ¬ (step x i = 2 ∧ step x (nextMark x i) = 2))
    (h22' : ¬ (step x (nextMark x i) = 2 ∧ step x (nextMark x (nextMark x i)) = 2))
    (h232 : ¬ (step x i = 2 ∧ step x (nextMark x i) = 3 ∧
      step x (nextMark x (nextMark x i)) = 2)) :
    quinticWeight x i = 40 * (step x i : ℚ) +
      4 * (indicator x [4, 3, 4] i + indicator x [3, 4, 4] i + indicator x [4, 4, 3] i +
        2 * indicator x [4, 4, 4] i) + (transfer x i - transfer x (nextMark x i)) := by
  have hn := h.next hi
  have hn' := h.next hn
  simp only [quinticWeight, doubleTail, tail_zero, tail_one h hi, tail_two h hi, tail_three h hi,
    tail_four h hi, tail_five h hi, tail_six h hi, tail_seven h hi, tail_eight h hi,
    tail_nine h hi, tail_two h hn, tail_three h hn, tail_four h hn, tail_five h hn,
    tail_six h hn, tail_seven h hn, tail_two h hn', tail_three h hn', tail_four h hn',
    tail_five h hn', transfer, indicator]
  have hm := step_mem x i
  have hm' := step_mem x (nextMark x i)
  have hm'' := step_mem x (nextMark x (nextMark x i))
  generalize step x i = a at hm h22 h33 h232 ⊢
  generalize step x (nextMark x i) = b at hm' h22 h22' h33 h33' h232 ⊢
  generalize step x (nextMark x (nextMark x i)) = c at hm'' h22' h33' h232 ⊢
  rcases hm with rfl | rfl | rfl <;> rcases hm' with rfl | rfl | rfl <;>
    rcases hm'' with rfl | rfl | rfl <;> norm_num at h22 <;> norm_num at h33 <;>
    norm_num at h22' <;> norm_num at h33' <;> norm_num at h232 <;> norm_num

theorem S_five (hp : 0 < p) (hx : Periodic (pair x 1) (p : ℤ))
    (h1 : S x p 1 = 0) (h2 : S x p 2 = 0) (h3 : S x p 3 = 0) (h4 : S x p 4 = 0) :
    S x p 5 = 4 * (gapCount x p [4, 3, 4] + gapCount x p [3, 4, 4] +
      gapCount x p [4, 4, 3] + 2 * gapCount x p [4, 4, 4]) := by
  have h := separated hp hx ⟨h1, h2⟩
  have ht : Periodic (transfer x) (p : ℤ) := by
    intro i
    simp only [transfer, periodic_indicator hx _ i]
  have he := fun i (hi : Mark x i) => quinticWeight_eq h hi
    (cubic_zero hp hx h1 h2 h3 hi).1 (cubic_zero hp hx h1 h2 h3 (h.next hi)).1
    (quartic_zero hp hx h1 h2 h3 h4 hi).1 (quartic_zero hp hx h1 h2 h3 h4 (h.next hi)).1
    (quartic_zero hp hx h1 h2 h3 h4 hi).2
  rw [S_five_marked hx h, marked_congr (p := p) he]
  simp only [marked_add, marked_mul, marked_sub, marked_step hx h, marked_next hx h ht, gapCount]
  ring

end JSR.Gap
