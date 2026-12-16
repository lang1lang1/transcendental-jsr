import JSR.Marked
import JSR.Quartic

/-! # The fourth gap identity -/

noncomputable section

namespace JSR.Gap

open Function
open scoped Classical

variable {x : Seq} {p : ℕ}

/-- Split the leftmost factor off a product of edges, translating it to the origin. -/
lemma peel (h : Periodic (pair x 1) (p : ℤ)) {f : ℤ → ℚ} (hf : Periodic f (p : ℤ))
    (j : ℤ) :
    block p (fun i => pair x 1 (i + j) * f i) =
      2 * marked x p (fun i => f (i - j)) - block p f := by
  have hs : Periodic (fun i => if Mark x i then f (i - j) else 0) (p : ℤ) := by
    intro i
    simp only [periodic_mark h i, hf.sub_const j i]
  rw [eq_sub_iff_add_eq, ← block_add, marked, ← block_shift hs j, ← block_smul]
  congr 1
  funext i
  rw [markVal_eq, markVal, add_sub_cancel_right]
  by_cases hm : Mark x (i + j) <;> simp [hm]
  ring

lemma Q_one (h : Periodic (pair x 1) (p : ℤ)) :
    Q x p 1 = 2 * marked x p (fun i => pair x 1 (i + 2)) - R x p 1 := by
  have he := peel h (h.add_const 2) 0
  norm_num [block_shift h] at he
  unfold Q four R
  norm_num
  exact he

lemma Q_two (h : Periodic (pair x 1) (p : ℤ)) :
    Q x p 2 = 2 * marked x p (fun i => pair x 1 (i + 1) * pair x 2 (i + 4)) -
      2 * marked x p (fun i => pair x 2 (i + 3)) + R x p 2 := by
  have hk : Periodic (fun i => pair x 1 (i + 1) * pair x 2 (i + 4)) (p : ℤ) :=
    (h.add_const 1).mul ((periodic_pair h 2).add_const 4)
  have he := peel h hk 0
  have hf := peel h ((periodic_pair h 2).add_const 4) 1
  simp only [add_zero, sub_zero, ← mul_assoc, pair_chain, show (1 : ℤ) + 1 = 2 by rfl] at he
  simp only [block_shift (periodic_pair h 2) 4, show ∀ i : ℤ, i - 1 + 4 = i + 3 by intro i; ring] at hf
  unfold Q four R
  rw [show (2 : ℤ) * 2 = 4 by rfl, he, hf]
  ring

lemma tail_product (x : Seq) (j k i : ℤ) :
    pair x k (i + (j + 1)) = tailPair x j i * tailPair x (j + k) i := by
  unfold tailPair
  rw [← pair_chain, ← mul_assoc, ← sq, pair_sq, one_mul, show i + (j + 1) = i + 1 + j by ring]

def quarticWeight (x : Seq) (i : ℤ) : ℚ :=
  -120 - 26 * tailPair x 2 i + 26 * tailPair x 3 i - 14 * tailPair x 4 i +
    6 * tailPair x 5 i - 6 * tailPair x 6 i + 2 * tailPair x 7 i +
    8 * (tailPair x 1 i * tailPair x 2 i) +
    4 * (tailPair x 1 i * (tailPair x 3 i * tailPair x 5 i)) -
    4 * (tailPair x 2 i * tailPair x 4 i)

lemma S_four_marked (hx : Periodic (pair x 1) (p : ℤ)) (h : Separated x) :
    S x p 4 = 36 * p + marked x p (quarticWeight x) := by
  have h0 : R x p 0 = p := by simp [R, block, pair]
  have hu : marked x p (tailPair x 0) = marked x p (fun _ => 1) :=
    marked_congr (fun i _ => tail_zero x i)
  have hv : marked x p (tailPair x 1) = -1 * marked x p (fun _ => 1) := by
    rw [← marked_mul]
    apply marked_congr
    intro i hi
    rw [tail_one h hi, mul_one]
  have hw : marked x p (fun _ => -120) = -120 * marked x p (fun _ => 1) := by
    rw [← marked_mul]
    simp
  have hstep (n : ℤ) := R_step hx n
  rw [S_four_R hx, Q_one hx, Q_two hx]
  have hq1 (i : ℤ) : pair x 1 (i + 2) = tailPair x 1 i * tailPair x 2 i :=
    tail_product x 1 1 i
  have hq2 (i : ℤ) : pair x 2 (i + 4) = tailPair x 3 i * tailPair x 5 i :=
    tail_product x 3 2 i
  have hq3 (i : ℤ) : pair x 2 (i + 3) = tailPair x 2 i * tailPair x 4 i :=
    tail_product x 2 2 i
  unfold quarticWeight
  simp only [marked_add, marked_sub, marked_mul, hw, hq1, hq2, hq3,
    show ∀ i : ℤ, pair x 1 (i + 1) = tailPair x 1 i by intro; rfl]
  have h1 := hstep 0
  have h2 := hstep 1
  have h3 := hstep 2
  have h4 := hstep 3
  have h5 := hstep 4
  have h6 := hstep 5
  have h7 := hstep 6
  have h8 := hstep 7
  norm_num [h0, hu, hv] at h1 h2 h3 h4 h5 h6 h7 h8
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8]

lemma periodic_indicator (hx : Periodic (pair x 1) (p : ℤ)) (w : List ℤ) :
    Periodic (indicator x w) (p : ℤ) := by
  induction w with
  | nil => intro; rfl
  | cons d w ih =>
      intro i
      simp only [indicator, nextMark, periodic_step hx i, add_right_comm i (p : ℤ), ih _]

lemma indicator_mem (x : Seq) (w : List ℤ) (i : ℤ) :
    indicator x w i = 0 ∨ indicator x w i = 1 := by
  induction w generalizing i with
  | nil => simp [indicator]
  | cons d w ih =>
      rw [indicator]
      split
      · exact ih _
      · exact Or.inl rfl

lemma marked_zero (hp : 0 < p) (hx : Periodic (pair x 1) (p : ℤ))
    {f : ℤ → ℚ} (hf : Periodic f (p : ℤ)) (hn : ∀ i, 0 ≤ f i) (hz : marked x p f = 0)
    {i : ℤ} (hi : Mark x i) : f i = 0 := by
  have hs : Periodic (fun i => if Mark x i then f i else 0) (p : ℤ) := by
    intro a
    simp only [periodic_mark hx a, hf a]
  have he := (block_shift hs i).trans hz
  have hnonneg (a : ℕ) (_ : a ∈ Finset.range p) :
      0 ≤ (if Mark x (↑a + i) then f (↑a + i) else 0) := by
    split
    · apply hn
    · exact le_rfl
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp he 0 (Finset.mem_range.mpr hp)
  simpa [hi] using h0

lemma indicator_le (x : Seq) (i : ℤ) :
    indicator x [2, 2, 2] i ≤ indicator x [2, 2] i ∧
      indicator x [2, 2, 2] i ≤ indicator x [2, 2] (nextMark x i) := by
  simp only [indicator]
  split_ifs <;> norm_num

/-- The occurrences of `22` extend both ways, including a one-gap period. -/
lemma cubic_zero (hp : 0 < p) (hx : Periodic (pair x 1) (p : ℤ))
    (h1 : S x p 1 = 0) (h2 : S x p 2 = 0) (h3 : S x p 3 = 0)
    {i : ℤ} (hi : Mark x i) :
    ¬ (step x i = 3 ∧ step x (nextMark x i) = 3) ∧
    ((step x i = 2 ∧ step x (nextMark x i) = 2) ↔
      (step x (nextMark x i) = 2 ∧ step x (nextMark x (nextMark x i)) = 2)) := by
  have h := separated hp hx ⟨h1, h2⟩
  have hnxt := marked_next hx h (periodic_indicator hx [2, 2])
  have ht : Periodic (fun a => indicator x [2, 2] (nextMark x a)) (p : ℤ) := by
    intro a
    simp only [nextMark, periodic_step hx a, add_right_comm a (p : ℤ),
      periodic_indicator hx [2, 2] _]
  let f := fun a => (indicator x [2, 2] a - indicator x [2, 2, 2] a) +
    (indicator x [2, 2] (nextMark x a) - indicator x [2, 2, 2] a) +
    2 * indicator x [3, 3] a
  have hf : Periodic f (p : ℤ) := by
    intro a
    simp only [f, ht a, periodic_indicator hx _ a]
  have hn (a : ℤ) : 0 ≤ f a := by
    have h33 := indicator_mem x [3, 3] a
    unfold f
    rcases h33 with he | he <;> linarith [(indicator_le x a).1, (indicator_le x a).2]
  have hz : marked x p f = 0 := by
    simp only [f, marked_add, marked_sub, marked_mul, hnxt]
    rw [S_three hp hx h1 h2, gapCount, gapCount, gapCount] at h3
    linarith
  have hz' := marked_zero hp hx hf hn hz hi
  simp only [f, indicator] at hz'
  split_ifs at hz' <;> norm_num at hz' <;> tauto

lemma tail_five (h : Separated x) {i : ℤ} (hi : Mark x i) :
    tailPair x 5 i =
      if step x i = 2 then -tailPair x 3 (nextMark x i) else
        if step x i = 3 then tailPair x 2 (nextMark x i) else 1 := by
  rcases step_mem x i with e | e | e
  · rw [show (5 : ℤ) = 2 + 3 by decide, tail_split, tail_two h hi]
    norm_num [nextMark, e]
  · rw [show (5 : ℤ) = 3 + 2 by decide, tail_split, tail_three h hi]
    norm_num [nextMark, e]
  · rw [show (5 : ℤ) = 4 + 1 by decide, tail_split, tail_four h hi,
      show i + 4 = nextMark x i by rw [nextMark, e], tail_one h (h.next hi)]
    norm_num [e]

lemma tail_seven (h : Separated x) {i : ℤ} (hi : Mark x i) :
    tailPair x 7 i =
      if step x i = 2 then -tailPair x 5 (nextMark x i) else
        if step x i = 3 then tailPair x 4 (nextMark x i) else -tailPair x 3 (nextMark x i) := by
  rcases step_mem x i with e | e | e
  · rw [show (7 : ℤ) = 2 + 5 by decide, tail_split, tail_two h hi]
    norm_num [nextMark, e]
  · rw [show (7 : ℤ) = 3 + 4 by decide, tail_split, tail_three h hi]
    norm_num [nextMark, e]
  · rw [show (7 : ℤ) = 4 + 3 by decide, tail_split, tail_four h hi]
    norm_num [nextMark, e]

def share (x : Seq) (i : ℤ) : ℚ := 16 * indicator x [2] i + 4 * indicator x [3] i

set_option maxHeartbeats 800000 in
lemma quarticWeight_eq (h : Separated x) {i : ℤ} (hi : Mark x i)
    (h33 : ¬ (step x i = 3 ∧ step x (nextMark x i) = 3))
    (h22 : (step x i = 2 ∧ step x (nextMark x i) = 2) ↔
      (step x (nextMark x i) = 2 ∧ step x (nextMark x (nextMark x i)) = 2)) :
    quarticWeight x i = -36 * (step x i : ℚ) +
      8 * indicator x [2, 2] i + 4 * indicator x [2, 3, 2] i +
      (share x i - share x (nextMark x i)) := by
  have hn := h.next hi
  have hn' := h.next hn
  simp only [quarticWeight, tail_one h hi, tail_two h hi, tail_three h hi, tail_four h hi,
    tail_five h hi, tail_six h hi, tail_seven h hi,
    tail_two h hn, tail_three h hn, tail_four h hn, tail_five h hn,
    tail_two h hn', tail_three h hn', share, indicator]
  have hm := step_mem x i
  have hm' := step_mem x (nextMark x i)
  have hm'' := step_mem x (nextMark x (nextMark x i))
  generalize step x i = a at hm h22 h33 ⊢
  generalize step x (nextMark x i) = b at hm' h22 h33 ⊢
  generalize step x (nextMark x (nextMark x i)) = c at hm'' h22 ⊢
  rcases hm with rfl | rfl | rfl <;> rcases hm' with rfl | rfl | rfl <;>
    rcases hm'' with rfl | rfl | rfl <;> norm_num at h22 <;> norm_num at h33 <;> norm_num

theorem S_four (hp : 0 < p) (hx : Periodic (pair x 1) (p : ℤ))
    (h1 : S x p 1 = 0) (h2 : S x p 2 = 0) (h3 : S x p 3 = 0) :
    S x p 4 = 8 * gapCount x p [2, 2] + 4 * gapCount x p [2, 3, 2] := by
  have h := separated hp hx ⟨h1, h2⟩
  have ht : Periodic (share x) (p : ℤ) := by
    intro i
    simp only [share, periodic_indicator hx _ i]
  have he := fun i (hi : Mark x i) => quarticWeight_eq h hi
    (cubic_zero hp hx h1 h2 h3 hi).1 (cubic_zero hp hx h1 h2 h3 hi).2
  rw [S_four_marked hx h, marked_congr (p := p) he]
  simp only [marked_add, marked_mul, marked_sub, marked_step hx h, marked_next hx h ht, gapCount]
  ring

end JSR.Gap
