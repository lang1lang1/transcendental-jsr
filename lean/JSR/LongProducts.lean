import JSR.Expansion

/-! Exact local products in degrees six and seven. -/

open Finset PowerSeries Function
noncomputable section
namespace JSR.Gap

variable {x : Seq} {p : ℕ}

lemma block_sample (h : Periodic (pair x 1) (p : ℤ)) (j : ℤ) (w : List ℤ) (b : ℤ) :
    block p (fun i => sample x j w (i - b)) = corr x p j w := by
  have hp : Periodic (sample x j w) (p : ℤ) := by
    intro i
    simp only [sample, add_right_comm i (p : ℤ), periodic_pair h j _]
  simpa only [sub_eq_add_neg, corr] using block_shift hp (-b)

set_option maxHeartbeats 2400000 in
theorem log6_expanded (x : Seq) (j i : ℤ) :
    -coeff 6 (g x j i) =
      (pair x j (i - j) * pair x j (i - j - j) * pair x j (i - j - j - j) * pair x j (i - j - j - j - j) * pair x j (i - j - j - j - j - j) * pair x j (i - j - j - j - j - j - j)) +
      9 * (pair x j (i - j) * pair x j (i - j - j) * pair x j (i - j - j - j) * pair x j (i - j - j - j - j)) +
      2 * (pair x j (i - j) * pair x j (i - j - j) * pair x j (i - j - j - j) * pair x j (i - j - j - j - j - j)) +
      2 * (pair x j (i - j) * pair x j (i - j - j) * pair x j (i - j - j - j - j) * pair x j (i - j - j - j - j - j)) +
      49 / 3 * (pair x j (i - j) * pair x j (i - j - j)) +
      2 * (pair x j (i - j) * pair x j (i - j - j - j) * pair x j (i - j - j - j - j) * pair x j (i - j - j - j - j - j)) +
      14 * (pair x j (i - j) * pair x j (i - j - j - j)) +
      6 * (pair x j (i - j) * pair x j (i - j - j - j - j)) +
      (pair x j (i - j - j) * pair x j (i - j - j - j) * pair x j (i - j - j - j - j) * pair x j (i - j - j - j - j - j)) +
      9 * (pair x j (i - j - j) * pair x j (i - j - j - j)) +
      2 * (pair x j (i - j - j) * pair x j (i - j - j - j - j)) +
      3 * (pair x j (i - j - j - j) * pair x j (i - j - j - j - j)) +
      29 / 3 := by
  rw [log_step]
  simp only [sum_range_succ, sum_range_zero, Nat.reduceAdd, Nat.reduceSub, inverse_zero,
    inverse_step, pair_pow]
  norm_num [Nat.choose]
  ring

theorem log6_sample (x : Seq) (j i : ℤ) :
    -coeff 6 (g x j i) =
      sample x j [0, 1, 2, 3, 4, 5] (i - 6 * j) +
      9 * sample x j [0, 1, 2, 3] (i - 4 * j) +
      2 * sample x j [0, 2, 3, 4] (i - 5 * j) +
      2 * sample x j [0, 1, 3, 4] (i - 5 * j) +
      49 / 3 * sample x j [0, 1] (i - 2 * j) +
      2 * sample x j [0, 1, 2, 4] (i - 5 * j) +
      14 * sample x j [0, 2] (i - 3 * j) +
      6 * sample x j [0, 3] (i - 4 * j) +
      sample x j [0, 1, 2, 3] (i - 5 * j) +
      9 * sample x j [0, 1] (i - 3 * j) +
      2 * sample x j [0, 2] (i - 4 * j) +
      3 * sample x j [0, 1] (i - 4 * j) +
      29 / 3 := by
  rw [log6_expanded]
  simp only [sample, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    show i - 6 * j + j * 5 = i - j by ring,
    show i - 6 * j + j * 4 = i - j - j by ring,
    show i - 6 * j + j * 3 = i - j - j - j by ring,
    show i - 6 * j + j * 2 = i - j - j - j - j by ring,
    show i - 6 * j + j * 1 = i - j - j - j - j - j by ring,
    show i - 6 * j + j * 0 = i - j - j - j - j - j - j by ring,
    show i - 4 * j + j * 3 = i - j by ring,
    show i - 4 * j + j * 2 = i - j - j by ring,
    show i - 4 * j + j * 1 = i - j - j - j by ring,
    show i - 4 * j + j * 0 = i - j - j - j - j by ring,
    show i - 5 * j + j * 4 = i - j by ring,
    show i - 5 * j + j * 3 = i - j - j by ring,
    show i - 5 * j + j * 2 = i - j - j - j by ring,
    show i - 5 * j + j * 0 = i - j - j - j - j - j by ring,
    show i - 5 * j + j * 1 = i - j - j - j - j by ring,
    show i - 2 * j + j * 1 = i - j by ring,
    show i - 2 * j + j * 0 = i - j - j by ring,
    show i - 3 * j + j * 2 = i - j by ring,
    show i - 3 * j + j * 0 = i - j - j - j by ring,
    show i - 3 * j + j * 1 = i - j - j by ring]
  ring

theorem log6_block (h : Periodic (pair x 1) (p : ℤ)) (j : ℤ) :
    block p (fun i => -coeff 6 (g x j i)) = G6 x p j := by
  simp only [log6_sample, block_add, block_smul, block_sample h, block_const, G6]
  ring


set_option maxHeartbeats 2400000 in
theorem log7_expanded (x : Seq) (j i : ℤ) :
    -coeff 7 (g x j i) =
      274 / 7 * (pair x j (i - j)) +
      26 * (pair x j (i - j - j)) +
      24 * (pair x j (i - j - j - j)) +
      9 * (pair x j (i - j - j - j - j)) +
      (pair x j (i - j) * pair x j (i - j - j) * pair x j (i - j - j - j) * pair x j (i - j - j - j - j) * pair x j (i - j - j - j - j - j) * pair x j (i - j - j - j - j - j - j) * pair x j (i - j - j - j - j - j - j - j)) +
      12 * (pair x j (i - j) * pair x j (i - j - j) * pair x j (i - j - j - j) * pair x j (i - j - j - j - j) * pair x j (i - j - j - j - j - j)) +
      2 * (pair x j (i - j) * pair x j (i - j - j) * pair x j (i - j - j - j) * pair x j (i - j - j - j - j) * pair x j (i - j - j - j - j - j - j)) +
      2 * (pair x j (i - j) * pair x j (i - j - j) * pair x j (i - j - j - j) * pair x j (i - j - j - j - j - j) * pair x j (i - j - j - j - j - j - j)) +
      42 * (pair x j (i - j) * pair x j (i - j - j) * pair x j (i - j - j - j)) +
      2 * (pair x j (i - j) * pair x j (i - j - j) * pair x j (i - j - j - j - j) * pair x j (i - j - j - j - j - j) * pair x j (i - j - j - j - j - j - j)) +
      24 * (pair x j (i - j) * pair x j (i - j - j) * pair x j (i - j - j - j - j)) +
      6 * (pair x j (i - j) * pair x j (i - j - j) * pair x j (i - j - j - j - j - j)) +
      2 * (pair x j (i - j) * pair x j (i - j - j - j) * pair x j (i - j - j - j - j) * pair x j (i - j - j - j - j - j) * pair x j (i - j - j - j - j - j - j)) +
      24 * (pair x j (i - j) * pair x j (i - j - j - j) * pair x j (i - j - j - j - j)) +
      4 * (pair x j (i - j) * pair x j (i - j - j - j) * pair x j (i - j - j - j - j - j)) +
      6 * (pair x j (i - j) * pair x j (i - j - j - j - j) * pair x j (i - j - j - j - j - j)) +
      (pair x j (i - j - j) * pair x j (i - j - j - j) * pair x j (i - j - j - j - j) * pair x j (i - j - j - j - j - j) * pair x j (i - j - j - j - j - j - j)) +
      12 * (pair x j (i - j - j) * pair x j (i - j - j - j) * pair x j (i - j - j - j - j)) +
      2 * (pair x j (i - j - j) * pair x j (i - j - j - j) * pair x j (i - j - j - j - j - j)) +
      2 * (pair x j (i - j - j) * pair x j (i - j - j - j - j) * pair x j (i - j - j - j - j - j)) +
      3 * (pair x j (i - j - j - j) * pair x j (i - j - j - j - j) * pair x j (i - j - j - j - j - j)) := by
  rw [log_step]
  simp only [sum_range_succ, sum_range_zero, Nat.reduceAdd, Nat.reduceSub, inverse_zero,
    inverse_step, pair_pow]
  norm_num [Nat.choose]
  ring

theorem log7_sample (x : Seq) (j i : ℤ) :
    -coeff 7 (g x j i) =
      274 / 7 * sample x j [0] (i - 1 * j) +
      26 * sample x j [0] (i - 2 * j) +
      24 * sample x j [0] (i - 3 * j) +
      9 * sample x j [0] (i - 4 * j) +
      sample x j [0, 1, 2, 3, 4, 5, 6] (i - 7 * j) +
      12 * sample x j [0, 1, 2, 3, 4] (i - 5 * j) +
      2 * sample x j [0, 2, 3, 4, 5] (i - 6 * j) +
      2 * sample x j [0, 1, 3, 4, 5] (i - 6 * j) +
      42 * sample x j [0, 1, 2] (i - 3 * j) +
      2 * sample x j [0, 1, 2, 4, 5] (i - 6 * j) +
      24 * sample x j [0, 2, 3] (i - 4 * j) +
      6 * sample x j [0, 3, 4] (i - 5 * j) +
      2 * sample x j [0, 1, 2, 3, 5] (i - 6 * j) +
      24 * sample x j [0, 1, 3] (i - 4 * j) +
      4 * sample x j [0, 2, 4] (i - 5 * j) +
      6 * sample x j [0, 1, 4] (i - 5 * j) +
      sample x j [0, 1, 2, 3, 4] (i - 6 * j) +
      12 * sample x j [0, 1, 2] (i - 4 * j) +
      2 * sample x j [0, 2, 3] (i - 5 * j) +
      2 * sample x j [0, 1, 3] (i - 5 * j) +
      3 * sample x j [0, 1, 2] (i - 5 * j) := by
  rw [log7_expanded]
  simp only [sample, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    show i - 1 * j + j * 0 = i - j by ring,
    show i - 2 * j + j * 0 = i - j - j by ring,
    show i - 3 * j + j * 0 = i - j - j - j by ring,
    show i - 4 * j + j * 0 = i - j - j - j - j by ring,
    show i - 7 * j + j * 6 = i - j by ring,
    show i - 7 * j + j * 5 = i - j - j by ring,
    show i - 7 * j + j * 4 = i - j - j - j by ring,
    show i - 7 * j + j * 3 = i - j - j - j - j by ring,
    show i - 7 * j + j * 2 = i - j - j - j - j - j by ring,
    show i - 7 * j + j * 1 = i - j - j - j - j - j - j by ring,
    show i - 7 * j + j * 0 = i - j - j - j - j - j - j - j by ring,
    show i - 5 * j + j * 4 = i - j by ring,
    show i - 5 * j + j * 3 = i - j - j by ring,
    show i - 5 * j + j * 2 = i - j - j - j by ring,
    show i - 5 * j + j * 1 = i - j - j - j - j by ring,
    show i - 5 * j + j * 0 = i - j - j - j - j - j by ring,
    show i - 6 * j + j * 5 = i - j by ring,
    show i - 6 * j + j * 4 = i - j - j by ring,
    show i - 6 * j + j * 3 = i - j - j - j by ring,
    show i - 6 * j + j * 2 = i - j - j - j - j by ring,
    show i - 6 * j + j * 0 = i - j - j - j - j - j - j by ring,
    show i - 6 * j + j * 1 = i - j - j - j - j - j by ring,
    show i - 3 * j + j * 2 = i - j by ring,
    show i - 3 * j + j * 1 = i - j - j by ring,
    show i - 4 * j + j * 3 = i - j by ring,
    show i - 4 * j + j * 2 = i - j - j by ring,
    show i - 4 * j + j * 1 = i - j - j - j by ring]
  ring

theorem log7_block (h : Periodic (pair x 1) (p : ℤ)) (j : ℤ) :
    block p (fun i => -coeff 7 (g x j i)) = G7 x p j := by
  simp only [log7_sample, block_add, block_smul, block_sample h, G7]
  ring

end JSR.Gap
