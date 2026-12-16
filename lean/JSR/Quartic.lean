import JSR.Cubic

/-! # The quartic coefficient and its two disconnected edge supports -/

noncomputable section

namespace JSR.Gap

open PowerSeries Finset Function

variable {x : Seq} {p : ℕ}

lemma coeff_four_mul (f g : PowerSeries ℚ) :
    coeff 4 (f * g) = constantCoeff f * coeff 4 g + coeff 1 f * coeff 3 g +
      coeff 2 f * coeff 2 g + coeff 3 f * coeff 1 g + coeff 4 f * constantCoeff g := by
  have h : antidiagonal 4 = {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} := by rfl
  rw [coeff_mul, h]
  simp [coeff_zero_eq_constantCoeff_apply, add_assoc]

lemma coeff_four_logOf {f : PowerSeries ℚ} (hf : constantCoeff f = 1) :
    coeff 4 (logOf f) = coeff 4 f - coeff 1 f * coeff 3 f - coeff 2 f ^ 2 / 2 +
      coeff 1 f ^ 2 * coeff 2 f - coeff 1 f ^ 4 / 4 := by
  rw [logOf_eq, coeff_subst_range (by simp [hf] : constantCoeff (f - 1) = 0)]
  norm_num [sum_range_succ, coeff_one, pow_succ, coeff_four_mul, coeff_three_mul,
    coeff_two_mul, coeff_one_mul, hf]
  ring

lemma coeff_three_inv {f : PowerSeries ℚ} (hf : constantCoeff f = 1) :
    coeff 3 (f⁻¹) = -coeff 1 f ^ 3 + 2 * coeff 1 f * coeff 2 f - coeff 3 f := by
  have h := congrArg (coeff 3) (PowerSeries.mul_inv_cancel f (by simp [hf]))
  rw [coeff_three_mul, hf, constantCoeff_inv, hf, coeff_one_inv hf, coeff_two_inv hf,
    coeff_one] at h
  norm_num at h
  linarith

lemma ratio_four (x : Seq) (j : ℤ) (n : ℕ) (i : ℤ) :
    coeff 4 (ratio x j (n + 4) i) =
      -(pair x j (i - j) * (2 * pair x j (i - j - j) + 2 * pair x j (i - j - j - j) +
        pair x j (i - j - j) * pair x j (i - j - j - j) * pair x j (i - j - j - j - j))) := by
  rw [ratio, map_sub, coeff_one, coeff_four_mul]
  norm_num [coeff_X, coeff_C_mul, coeff_three_inv (ratio_const ..), ratio_one,
    ratio_two, ratio_three]
  have hm := pair_sq x j (i - j - j)
  left
  linear_combination (pair x j (i - j - j) + 2 * pair x j (i - j - j - j)) * hm

def four (x : Seq) (j i : ℤ) : ℚ := pair x j i * pair x j (i + 2 * j)

def Q (x : Seq) (p : ℕ) (j : ℤ) : ℚ := block p (four x j)

lemma g_four (x : Seq) (j i : ℤ) :
    coeff 4 (g x j i) = -(7 / 4 + 3 * pair x (2 * j) (i - 2 * j) +
      pair x (2 * j) (i - 3 * j) + 2 * four x j (i - 3 * j) + pair x (4 * j) (i - 4 * j)) := by
  have he (k : ℤ) : pair x (2 * j) (k - j - j) =
      pair x j (k - j - j) * pair x j (k - j) := by
    rw [two_mul, ← pair_chain, sub_add_cancel]
  have hf : pair x (4 * j) (i - 4 * j) =
      pair x j (i - j - j - j - j) * pair x j (i - j - j - j) *
      (pair x j (i - j - j) * pair x j (i - j)) := by
    rw [show 4 * j = 2 * j + 2 * j by ring, ← pair_chain,
      show i - (2 * j + 2 * j) + 2 * j = i - 2 * j by ring,
      show i - (2 * j + 2 * j) = i - j - j - j - j by ring, he, show i - 2 * j = i - j - j by ring, he]
  rw [g, coeff_mk, coeff_four_logOf (ratio_const ..), ratio_one, ratio_two, ratio_three,
    ratio_four, hf, four, show i - 3 * j + 2 * j = i - j by ring,
    show i - 2 * j = i - j - j by ring, show i - 3 * j = i - j - j - j by ring, he, he]
  generalize ha : pair x j (i - j) = a
  generalize hb : pair x j (i - j - j) = b
  have ha2 := pair_sq x j (i - j)
  have hb2 := pair_sq x j (i - j - j)
  rw [ha] at ha2
  rw [hb] at hb2
  linear_combination -(1 + b * pair x j (i - j - j - j) + b ^ 2 / 2 + a * b +
    (a ^ 2 + 1) / 4) * ha2 - 1 / 2 * hb2

lemma subst_T_four (f : PowerSeries ℚ) :
    coeff 4 (f.subst (T X)) = -2 * coeff 1 f := by
  rw [coeff_subst_range T_const]
  norm_num [sum_range_succ, T, mul_pow, ← pow_mul, coeff_X_pow_mul', coeff_one,
    coeff_one_inv (show constantCoeff ((1 + X : PowerSeries ℚ) ^ 2) = 1 by simp),
    coeff_one_pow, coeff_X]
  ring

lemma K_four : coeff 4 K = -11 / 36 := by
  rw [K, coeff_mk]
  have h1 : coeff 4 (logOf (1 + T X)) = -2 := by
    simp [logOf_eq, subst_T_four]
  have h2 : coeff 4 (logOf (1 + T (T X))) = 0 := by
    have h2' : constantCoeff (T (T X)) = 0 := by simp [T]
    rw [logOf_eq, add_sub_cancel_left, coeff_subst_range h2']
    norm_num [sum_range_succ, T, mul_pow, ← pow_mul, mul_assoc, coeff_X_pow_mul']
  have h3 : coeff 4 (logOf (1 + T (T (T X)))) = 0 := by
    have h3' : constantCoeff (T (T (T X))) = 0 := by simp [T]
    rw [logOf_eq, add_sub_cancel_left, coeff_subst_range h3']
    norm_num [sum_range_succ, T, mul_pow, ← pow_mul, mul_assoc, coeff_X_pow_mul']
  norm_num [sum_range_succ, Function.iterate_succ_apply', h1, h2, h3]

lemma local_four (x : Seq) (i : ℤ) :
    coeff 4 (localSeries x i) = -1 +
      (6 * pair x 2 (i - 2) + 2 * pair x 2 (i - 3) + 4 * four x 1 (i - 3) +
        2 * pair x 4 (i - 4)) +
      (3 * pair x 4 (i - 4) + pair x 4 (i - 6) + 2 * four x 2 (i - 6) + pair x 8 (i - 8)) +
      (-10 * pair x 1 (i - 1) + -4 * pair x 5 (i - 5) + -2 * pair x 7 (i - 7)) := by
  norm_num [localSeries, K_four, g_four, subst_T_four, K_one, g_one]
  ring

lemma block_four (h : Periodic (pair x 1) (p : ℤ)) (j k : ℤ) :
    block p (fun i => four x j (i - k)) = Q x p j := by
  have hf : Periodic (four x j) (p : ℤ) :=
    (periodic_pair h j).mul ((periodic_pair h j).add_const (2 * j))
  simpa only [sub_eq_add_neg, Q] using block_shift hf (-k)

theorem S_four_R (h : Periodic (pair x 1) (p : ℤ)) :
    S x p 4 = - (p : ℚ) - 10 * R x p 1 + 8 * R x p 2 + 6 * R x p 4 -
      4 * R x p 5 - 2 * R x p 7 + R x p 8 + 4 * Q x p 1 + 2 * Q x p 2 := by
  simp only [S, local_four, block_add, block_smul, block_pair h, block_four h, block_const]
  ring

end JSR.Gap
