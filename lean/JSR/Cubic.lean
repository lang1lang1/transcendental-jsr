import JSR.Gaps

/-!
# The cubic coefficient of the logarithmic deficit

The power series are evaluated at the original sampled paths. Translating
over a period then collects the terms into pair correlations.
-/

noncomputable section

namespace JSR.Gap

open PowerSeries Finset Function

variable {x : Seq} {p : ℕ}

lemma coeff_three_mul (f g : PowerSeries ℚ) :
    coeff 3 (f * g) = constantCoeff f * coeff 3 g + coeff 1 f * coeff 2 g +
      coeff 2 f * coeff 1 g + coeff 3 f * constantCoeff g := by
  have h : antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by rfl
  rw [coeff_mul, h]
  simp [coeff_zero_eq_constantCoeff_apply, add_assoc]

lemma coeff_three_logOf {f : PowerSeries ℚ} (hf : constantCoeff f = 1) :
    coeff 3 (logOf f) = coeff 3 f - coeff 1 f * coeff 2 f + coeff 1 f ^ 3 / 3 := by
  rw [logOf_eq, coeff_subst_range (by simp [hf] : constantCoeff (f - 1) = 0)]
  norm_num [sum_range_succ, coeff_one, pow_succ, coeff_three_mul, coeff_two_mul, coeff_one_mul, hf]
  ring

lemma coeff_two_inv {f : PowerSeries ℚ} (hf : constantCoeff f = 1) :
    coeff 2 (f⁻¹) = coeff 1 f ^ 2 - coeff 2 f := by
  have h := congrArg (coeff 2) (PowerSeries.mul_inv_cancel f (by simp [hf]))
  rw [coeff_two_mul, hf, constantCoeff_inv, hf, coeff_one_inv hf, coeff_one] at h
  norm_num at h
  linarith

lemma ratio_two (x : Seq) (j : ℤ) (n : ℕ) (i : ℤ) :
    coeff 2 (ratio x j (n + 2) i) = -(pair x j (i - j) * pair x j (i - j - j)) := by
  rw [ratio, map_sub, coeff_one, coeff_two_mul]
  norm_num [coeff_X, coeff_C_mul, coeff_one_inv (ratio_const ..), ratio_one]

lemma ratio_three (x : Seq) (j : ℤ) (n : ℕ) (i : ℤ) :
    coeff 3 (ratio x j (n + 3) i) =
      -(pair x j (i - j) * (1 + pair x j (i - j - j) * pair x j (i - j - j - j))) := by
  rw [ratio, map_sub, coeff_one, coeff_three_mul]
  norm_num [coeff_X, coeff_C_mul, coeff_two_inv (ratio_const ..), ratio_one, ratio_two, pair_sq]

lemma g_three (x : Seq) (j i : ℤ) :
    coeff 3 (g x j i) = -(4 / 3 * pair x j (i - j) + pair x j (i - 2 * j) +
      pair x (3 * j) (i - 3 * j)) := by
  have e : pair x (3 * j) (i - 3 * j) =
      pair x j (i - j - j - j) * pair x j (i - j - j) * pair x j (i - j) := by
    rw [show 3 * j = j + j + j by ring, ← sub_sub, ← sub_sub,
      ← pair_chain x (j + j) j, show i - j - j - j + (j + j) = i - j by ring,
      ← pair_chain x j j, sub_add_cancel]
  rw [g, coeff_mk, coeff_three_logOf (ratio_const ..), ratio_one, ratio_two, ratio_three, e,
    show i - 2 * j = i - j - j by ring]
  generalize ha : pair x j (i - j) = a
  have ha2 := pair_sq x j (i - j)
  rw [ha] at ha2
  linear_combination -(a / 3 + pair x j (i - j - j)) * ha2

lemma subst_T_three (f : PowerSeries ℚ) :
    coeff 3 (f.subst (T X)) = coeff 1 f := by
  rw [coeff_subst_range T_const]
  norm_num [sum_range_succ, T, mul_pow, ← pow_mul, coeff_X_pow_mul', coeff_one,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_inv]

lemma K_three : coeff 3 K = 2 / 9 := by
  rw [K, coeff_mk]
  have h1 : coeff 3 (logOf (1 + T X)) = 1 := by
    simp [logOf_eq, subst_T_three]
  have h2 : coeff 3 (logOf (1 + T (T X))) = 0 := by
    have h2' : constantCoeff (T (T X)) = 0 := by simp [T]
    rw [logOf_eq, add_sub_cancel_left, coeff_subst_range h2']
    norm_num [sum_range_succ, T, mul_pow, ← pow_mul, mul_assoc, coeff_X_pow_mul']
  norm_num [sum_range_succ, Function.iterate_succ_apply', h1, h2]

lemma local_three (x : Seq) (i : ℤ) :
    coeff 3 (localSeries x i) = 10 / 3 +
      (8 / 3 * pair x 1 (i - 1) + 2 * pair x 1 (i - 2) + 2 * pair x 3 (i - 3)) +
      (4 / 3 * pair x 2 (i - 2) + pair x 2 (i - 4) + pair x 6 (i - 6)) +
      (5 * pair x 1 (i - 1) + 2 * pair x 5 (i - 5) + pair x 7 (i - 7)) := by
  norm_num [localSeries, K_three, g_three, subst_T_three, K_one, g_one]
  ring

theorem S_three_R (h : Periodic (pair x 1) (p : ℤ)) :
    S x p 3 = 10 / 3 * p + 29 / 3 * R x p 1 + 7 / 3 * R x p 2 +
      2 * R x p 3 + 2 * R x p 5 + R x p 6 + R x p 7 := by
  simp only [S, local_three, block_add, block_smul, block_pair h, block_const]
  ring

end JSR.Gap
