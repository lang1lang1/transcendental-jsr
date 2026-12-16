import JSR.Cubic
import JSR.GapBits

/-!
# Period sums on successive marked edges

Each mark receives the sites from that mark up to the next one. This partition
gives the sum of the gaps and invariance of the mark sum under taking successors.
-/

noncomputable section

namespace JSR.Gap

open Function
open scoped Classical

variable {x : Seq} {p : ℕ}

/-- The local restrictions after the first two coefficients vanish. -/
structure Separated (x : Seq) : Prop where
  disjoint : ∀ i, Mark x i → ¬ Mark x (i + 1)
  cover : ∀ i, ¬ Alternating x i
  gap : ∀ i, Mark x i → GapAt x i (step x i)

lemma separated (hp : 0 < p) (h : Periodic (pair x 1) (p : ℤ))
    (h12 : S x p 1 = 0 ∧ S x p 2 = 0) : Separated x :=
  ⟨((S_one_two_zero_iff hp h).mp h12).1, ((S_one_two_zero_iff hp h).mp h12).2,
    step_correct hp h h12⟩

lemma Separated.next (h : Separated x) {i : ℤ} (hi : Mark x i) :
    Mark x (nextMark x i) := (h.gap i hi).2.2.1

lemma periodic_step (h : Periodic (pair x 1) (p : ℤ)) :
    Periodic (step x) (p : ℤ) := by
  intro i
  have aux (j : ℤ) : Mark x (i + ↑p + j) ↔ Mark x (i + j) := by
    rw [add_right_comm, periodic_mark h (i + j)]
  unfold step
  have h2 := aux 2
  have h3 := aux 3
  unfold Mark at h2 h3
  split_ifs <;> tauto

def marked (x : Seq) (p : ℕ) (f : ℤ → ℚ) : ℚ :=
  block p (fun i => if Mark x i then f i else 0)

lemma marked_add (x : Seq) (p : ℕ) (f g : ℤ → ℚ) :
    marked x p (fun i => f i + g i) = marked x p f + marked x p g := by
  unfold marked
  rw [← block_add]
  congr 1
  funext i
  by_cases h : Mark x i <;> simp [h]

lemma marked_mul (x : Seq) (p : ℕ) (a : ℚ) (f : ℤ → ℚ) :
    marked x p (fun i => a * f i) = a * marked x p f := by
  unfold marked
  rw [← block_smul]
  simp [mul_ite]

lemma marked_sub (x : Seq) (p : ℕ) (f g : ℤ → ℚ) :
    marked x p (fun i => f i - g i) = marked x p f - marked x p g := by
  rw [show (fun i => f i - g i) = (fun i => f i + -1 * g i) by simp [sub_eq_add_neg],
    marked_add, marked_mul, neg_one_mul, ← sub_eq_add_neg]

lemma marked_congr {f g : ℤ → ℚ} (h : ∀ i, Mark x i → f i = g i) :
    marked x p f = marked x p g := by
  unfold marked
  congr 1
  funext i
  by_cases hi : Mark x i <;> simp [hi, h i]

def piece (x : Seq) (f : ℤ → ℚ) (a i : ℤ) : ℚ :=
  if Mark x i ∧ a < step x i then f (i + a) else 0

lemma piece_sum (h : Separated x) (f : ℤ → ℚ) (i : ℤ) :
    piece x f 0 i + piece x f 1 (i - 1) + piece x f 2 (i - 2) + piece x f 3 (i - 3) =
      f i := by
  have ha := h.cover (i - 3)
  have h1 := h.disjoint (i - 3)
  have h2 := h.disjoint (i - 2)
  have h3 := h.disjoint (i - 1)
  unfold Alternating at ha
  have ht (a : ℤ) :
      (2 < step x a ↔ ¬ Mark x (a + 2)) ∧
      (3 < step x a ↔ ¬ Mark x (a + 2) ∧ ¬ Mark x (a + 3)) := by
    unfold step Mark
    split_ifs <;> simp_all
  have h4 := (ht (i - 2)).1
  have h5 := (ht (i - 3)).2
  have h0 : 0 < step x i := by have := step_mem x i; omega
  have h1' : 1 < step x (i - 1) := by have := step_mem x (i - 1); omega
  simp only [show i - 3 + 1 = i - 2 by ring, show i - 2 + 1 = i - 1 by ring,
    show i - 3 + 2 = i - 1 by ring, sub_add_cancel] at ha h1 h2 h3 h4 h5
  simp only [piece, add_zero, sub_add_cancel, h0, h1', h4, h5, and_true]
  grind only

/-- Sum of `f` from a mark up to, but excluding, its successor. -/
def segment (x : Seq) (f : ℤ → ℚ) (i : ℤ) : ℚ :=
  f i + f (i + 1) + (if 2 < step x i then f (i + 2) else 0) +
    (if 3 < step x i then f (i + 3) else 0)

theorem marked_segment (hx : Periodic (pair x 1) (p : ℤ)) (h : Separated x)
    {f : ℤ → ℚ} (hf : Periodic f (p : ℤ)) :
    marked x p (segment x f) = block p f := by
  have hs (a : ℤ) : Periodic (piece x f a) (p : ℤ) := by
    intro i
    simp only [piece, periodic_mark hx i, periodic_step hx i, hf.add_const a i]
  have hb (a : ℤ) : block p (fun i => piece x f a (i - a)) = block p (piece x f a) := by
    simpa only [sub_eq_add_neg] using block_shift (hs a) (-a)
  have ht : block p f = block p (fun i => piece x f 0 i + piece x f 1 (i - 1) +
      piece x f 2 (i - 2) + piece x f 3 (i - 3)) := by
    simp_rw [piece_sum h]
  rw [ht, block_add, block_add, block_add, hb, hb, hb, ← block_add, ← block_add, ← block_add]
  unfold marked
  congr 1
  funext i
  have hm := step_mem x i
  by_cases hi : Mark x i <;> simp [piece, segment, hi, show 0 < step x i by omega,
    show 1 < step x i by omega]

lemma marked_step (hx : Periodic (pair x 1) (p : ℤ)) (h : Separated x) :
    marked x p (fun i => (step x i : ℚ)) = p := by
  rw [← mul_one (p : ℚ), ← block_const, ← marked_segment hx h (fun _ => rfl)]
  apply marked_congr
  intro i _
  rcases step_mem x i with he | he | he <;> norm_num [segment, he]

theorem marked_next (hx : Periodic (pair x 1) (p : ℤ)) (h : Separated x)
    {f : ℤ → ℚ} (hf : Periodic f (p : ℤ)) :
    marked x p (fun i => f (nextMark x i)) = marked x p f := by
  have hs : Periodic (fun i => f (i + 1) - f i) (p : ℤ) := by
    intro i; simp only [hf.add_const 1 i, hf i]
  have he := marked_segment hx h hs
  have hz : block p (fun i => f (i + 1) - f i) = 0 := by
    unfold block
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (block_shift_one hf)
  rw [hz] at he
  rw [← sub_eq_zero, ← marked_sub, ← he]
  apply marked_congr
  intro i _
  rcases step_mem x i with e | e | e <;> norm_num [segment, nextMark, e, add_assoc]

/-- Sign product on the `j` edges immediately following edge `i`. -/
def tailPair (x : Seq) (j i : ℤ) : ℚ := pair x j (i + 1)

lemma tail_zero (x : Seq) (i : ℤ) : tailPair x 0 i = 1 := by simp [tailPair, pair]

lemma tail_one (h : Separated x) {i : ℤ} (hi : Mark x i) : tailPair x 1 i = -1 :=
  (sq_eq_one_iff.mp (pair_sq x 1 (i + 1))).resolve_left
    (mt (edge_one_iff x _).mp (h.disjoint i hi))

lemma tail_succ (x : Seq) (j i : ℤ) :
    tailPair x (j + 1) i = tailPair x j i * pair x 1 (i + (j + 1)) := by
  unfold tailPair
  rw [show i + (j + 1) = i + 1 + j by ring, pair_chain]

lemma tail_two (h : Separated x) {i : ℤ} (hi : Mark x i) :
    tailPair x 2 i = if step x i = 2 then -1 else 1 := by
  have he : Mark x (i + 2) ↔ step x i = 2 := by
    unfold step Mark
    split_ifs <;> simp_all
  rw [show (2 : ℤ) = 1 + 1 by decide, tail_succ, tail_one h hi]
  norm_num
  rw [markVal_eq, markVal, he]
  split <;> norm_num

lemma tail_three (h : Separated x) {i : ℤ} (hi : Mark x i) :
    tailPair x 3 i = if step x i = 4 then -1 else 1 := by
  have he : Mark x (i + 3) ↔ step x i = 3 := by
    rcases step_mem x i with e | e | e
    · have hm := h.next hi
      rw [nextMark, e] at hm
      have hn := h.disjoint _ hm
      rw [show i + 2 + 1 = i + 3 by ring] at hn
      simp [e, hn]
    · have hm := h.next hi
      rw [nextMark, e] at hm
      simp [e, hm]
    · have hn := (h.gap i hi).2.2.2 3 (by decide) (by omega)
      simp [e, hn]
  rw [show (3 : ℤ) = 2 + 1 by decide, tail_succ, tail_two h hi, markVal_eq, markVal]
  rcases step_mem x i with e | e | e <;> norm_num [he, e]

lemma tail_split (x : Seq) (a b i : ℤ) :
    tailPair x (a + b) i = tailPair x a i * tailPair x b (i + a) := by
  unfold tailPair
  rw [add_right_comm i a, pair_chain]

lemma tail_four (h : Separated x) {i : ℤ} (hi : Mark x i) :
    tailPair x 4 i = if step x i = 2 then -tailPair x 2 (nextMark x i) else -1 := by
  have hn := h.next hi
  rcases step_mem x i with e | e | e
  · rw [show (4 : ℤ) = 2 + 2 by decide, tail_split, tail_two h hi]
    simp [nextMark, e]
  · rw [show (4 : ℤ) = 3 + 1 by decide, tail_split, tail_three h hi,
      show i + 3 = nextMark x i by rw [nextMark, e], tail_one h hn]
    norm_num [e]
  · rw [show (4 : ℤ) = 3 + 1 by decide, tail_succ, tail_three h hi,
      show i + (3 + 1) = nextMark x i by rw [nextMark, e]; ring, (edge_one_iff ..).mpr hn]
    norm_num [e]

lemma tail_six (h : Separated x) {i : ℤ} (hi : Mark x i) :
    tailPair x 6 i =
      if step x i = 2 then -tailPair x 4 (nextMark x i) else
        if step x i = 3 then tailPair x 3 (nextMark x i) else -tailPair x 2 (nextMark x i) := by
  rcases step_mem x i with e | e | e
  · rw [show (6 : ℤ) = 2 + 4 by decide, tail_split, tail_two h hi]
    norm_num [nextMark, e]
  · rw [show (6 : ℤ) = 3 + 3 by decide, tail_split, tail_three h hi]
    norm_num [nextMark, e]
  · rw [show (6 : ℤ) = 4 + 2 by decide, tail_split, tail_four h hi]
    norm_num [nextMark, e]

/-- Splitting at the first selected mark of an interval support. -/
lemma R_step (h : Periodic (pair x 1) (p : ℤ)) (j : ℤ) :
    R x p (j + 1) + R x p j = 2 * marked x p (tailPair x j) := by
  unfold R marked
  rw [← block_shift_one (periodic_pair h j), ← block_add, ← block_smul]
  congr 1
  funext i
  rw [show j + 1 = 1 + j by ring, ← pair_chain, markVal_eq, markVal, tailPair]
  by_cases hm : Mark x i <;> simp [hm]
  ring

def cubicWeight (x : Seq) (i : ℤ) : ℚ :=
  26 + 8 * tailPair x 2 i - 4 * tailPair x 3 i + 4 * tailPair x 4 i + 2 * tailPair x 6 i

lemma S_three_marked (hx : Periodic (pair x 1) (p : ℤ)) (h : Separated x) :
    S x p 3 = -8 * p + marked x p (cubicWeight x) := by
  have h0 : R x p 0 = p := by simp [R, block, pair]
  have hu : marked x p (tailPair x 0) = marked x p (fun _ => 1) :=
    marked_congr (fun i _ => tail_zero x i)
  have hv : marked x p (tailPair x 1) = -1 * marked x p (fun _ => 1) := by
    rw [← marked_mul]
    apply marked_congr
    intro i hi
    rw [tail_one h hi, mul_one]
  have hw : marked x p (fun _ => 26) = 26 * marked x p (fun _ => 1) := by
    rw [← marked_mul]
    simp
  have hstep (n : ℤ) := R_step hx n
  rw [S_three_R hx]
  unfold cubicWeight
  simp only [marked_add, marked_sub, marked_mul, hw]
  have h1 := hstep 0
  have h2 := hstep 1
  have h3 := hstep 2
  have h4 := hstep 3
  have h5 := hstep 4
  have h6 := hstep 5
  have h7 := hstep 6
  norm_num [h0, hu, hv] at h1 h2 h3 h4 h5 h6 h7
  linarith only [h1, h2, h3, h4, h5, h6, h7]

/-- Indicator for a list of gaps read at a mark. -/
def indicator (x : Seq) : List ℤ → ℤ → ℚ
  | [], _ => 1
  | a :: w, i => if step x i = a then indicator x w (nextMark x i) else 0

def gapCount (x : Seq) (p : ℕ) (w : List ℤ) : ℚ := marked x p (indicator x w)

/-- Each letter of the gap word specifies the exact position of the next mark. -/
def Occurs (x : Seq) : List ℤ → ℤ → Prop
  | [], i => Mark x i
  | a :: w, i => GapAt x i a ∧ Occurs x w (i + a)

lemma indicator_spec (h : Separated x) (w : List ℤ) (i : ℤ) (hi : Mark x i) :
    indicator x w i = if Occurs x w i then 1 else 0 := by
  induction w generalizing i with
  | nil => simp [indicator, Occurs, hi]
  | cons a w ih =>
      rw [indicator, Occurs]
      by_cases ha : step x i = a
      · subst a
        simp [h.gap _ hi]
        exact ih _ (h.next hi)
      · have hg : ¬ GapAt x i a := fun e => ha (gap_unique (h.gap _ hi) e)
        simp [ha, hg]

lemma occurs_mark {w : List ℤ} {i : ℤ} (ho : Occurs x w i) : Mark x i := by
  cases w with
  | nil => exact ho
  | cons a w => exact ho.1.2.1

lemma gapCount_spec (h : Separated x) (w : List ℤ) :
    gapCount x p w = count p (Occurs x w) := by
  unfold gapCount marked count
  congr 1
  funext i
  by_cases hi : Mark x i
  · rw [ite_eq_left hi, indicator_spec h _ _ hi]
  · simp [hi, mt (occurs_mark (w := w)) hi]

/-- The contribution at a mark after moving the single-gap term to its two neighbors. -/
lemma cubicWeight_eq (h : Separated x) {i : ℤ} (hi : Mark x i) :
    cubicWeight x i = 8 * (step x i : ℚ) +
      4 * (indicator x [2, 2] i - indicator x [2, 2, 2] i + indicator x [3, 3] i +
        indicator x [2] (nextMark x i) - indicator x [2] i) := by
  have hn := h.next hi
  rw [cubicWeight, tail_two h hi, tail_three h hi, tail_four h hi, tail_six h hi,
      tail_four h hn, tail_three h hn, tail_two h hn, tail_two h (h.next hn)]
  simp only [indicator]
  have hm := step_mem x i
  have hm' := step_mem x (nextMark x i)
  generalize step x i = a at hm ⊢
  generalize step x (nextMark x i) = b at hm' ⊢
  generalize step x (nextMark x (nextMark x i)) = c
  rcases hm with rfl | rfl | rfl <;> rcases hm' with rfl | rfl | rfl <;> norm_num
  split <;> norm_num

theorem S_three (hp : 0 < p) (hx : Periodic (pair x 1) (p : ℤ))
    (h1 : S x p 1 = 0) (h2 : S x p 2 = 0) :
    S x p 3 = 4 * (gapCount x p [2, 2] - gapCount x p [2, 2, 2] + gapCount x p [3, 3]) := by
  have h := separated hp hx ⟨h1, h2⟩
  have ht : Periodic (indicator x [2]) (p : ℤ) := by
    intro i
    simp only [indicator, periodic_step hx i]
  rw [S_three_marked hx h, marked_congr (p := p) (fun _ hi => cubicWeight_eq h hi)]
  simp only [marked_add, marked_mul, marked_sub, marked_step hx h, marked_next hx h ht, gapCount]
  ring

end JSR.Gap
