import JSR.Gaps

/-! # Sampled products on finite supports -/

noncomputable section

namespace JSR.Gap

def sample (x : Seq) (j : ℤ) (w : List ℤ) (i : ℤ) : ℚ :=
  (w.map fun a => pair x j (i + j * a)).prod

def corr (x : Seq) (p : ℕ) (j : ℤ) (w : List ℤ) : ℚ :=
  block p (sample x j w)

def G6 (x : Seq) (p : ℕ) (j : ℤ) : ℚ :=
  corr x p j [0, 1, 2, 3, 4, 5] + 10 * corr x p j [0, 1, 2, 3] +
    2 * corr x p j [0, 2, 3, 4] + 2 * corr x p j [0, 1, 3, 4] +
    85 / 3 * corr x p j [0, 1] + 2 * corr x p j [0, 1, 2, 4] +
    16 * corr x p j [0, 2] + 6 * corr x p j [0, 3] + 29 / 3 * p

def G7 (x : Seq) (p : ℕ) (j : ℤ) : ℚ :=
  687 / 7 * corr x p j [0] + corr x p j [0, 1, 2, 3, 4, 5, 6] +
    13 * corr x p j [0, 1, 2, 3, 4] + 2 * corr x p j [0, 2, 3, 4, 5] +
    2 * corr x p j [0, 1, 3, 4, 5] + 57 * corr x p j [0, 1, 2] +
    2 * corr x p j [0, 1, 2, 4, 5] + 26 * corr x p j [0, 2, 3] +
    6 * corr x p j [0, 3, 4] + 2 * corr x p j [0, 1, 2, 3, 5] +
    26 * corr x p j [0, 1, 3] + 4 * corr x p j [0, 2, 4] + 6 * corr x p j [0, 1, 4]

def rowSix (x : Seq) (p : ℕ) : ℚ :=
  2 * G6 x p 1 + G6 x p 2 - (p : ℚ) / 6 -
    4 * (3 * p + 5 * corr x p 1 [0] + 2 * corr x p 5 [0] + corr x p 7 [0]) +
    (5 / 2 * p + 5 * corr x p 1 [0, 1] + 2 * corr x p 5 [0, 1] + corr x p 7 [0, 1])

def rowSeven (x : Seq) (p : ℕ) : ℚ :=
  2 * G7 x p 1 + G7 x p 2 + (p : ℚ) / 7 +
    5 * (3 * p + 5 * corr x p 1 [0] + 2 * corr x p 5 [0] + corr x p 7 [0]) -
    4 * (5 / 2 * p + 5 * corr x p 1 [0, 1] + 2 * corr x p 5 [0, 1] + corr x p 7 [0, 1])

end JSR.Gap
