import JSR.LongProducts
import JSR.Fifth

/-! Contributions from both scales to the sixth and seventh period coefficients. -/

noncomputable section
namespace JSR.Gap

open PowerSeries Finset Function

variable {x : Seq} {p : ℕ}

lemma corr_single (x : Seq) (p : ℕ) (j : ℤ) : corr x p j [0] = R x p j := by
  simp [corr, block, sample, R]

lemma corr_double (x : Seq) (p : ℕ) (j : ℤ) : corr x p j [0,1] = R x p (2*j) := by
  simp [corr, block, sample, R, pair_chain, two_mul]

lemma tau_dvd_cube (n : ℕ) : X ^ 3 ∣ T^[n + 1] X := by
  induction n with
  | zero => exact dvd_mul_right _ _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact dvd_mul_of_dvd_left (dvd_pow ih (by decide : 3 ≠ 0)) _

lemma subst_T_six (f : PowerSeries ℚ) :
    coeff 6 (f.subst (T X)) = -4 * coeff 1 f + coeff 2 f := by
  rw [coeff_subst_range T_const]
  have h : constantCoeff ((1 + X : PowerSeries ℚ)^2) = 1 := by simp
  norm_num [sum_range_succ, T, mul_pow, ← pow_mul, coeff_X_pow_mul', coeff_one,
    coeff_three_inv h]
  norm_num [sq, coeff_three_mul, coeff_two_mul, coeff_one_mul, coeff_X, coeff_one]
  ring

lemma K_six : coeff 6 K = -5 / 9 := by
  rw [K, coeff_mk]
  have h1 : coeff 6 (logOf (1 + T X)) = -9/2 := by
    norm_num [logOf_eq, subst_T_six]
  have ht (f : PowerSeries ℚ) (hf : X ^ 3 ∣ f) :
      coeff 6 (logOf (1 + T f)) = 0 := by
    obtain ⟨b, rfl⟩ := hf
    rw [logOf_eq, add_sub_cancel_left, coeff_subst_range (by simp [T] :
      constantCoeff (T (X ^ 3 * b)) = 0)]
    norm_num [sum_range_succ, T, mul_pow, ← pow_mul, mul_assoc, coeff_X_pow_mul']
  have h2 := ht _ (tau_dvd_cube 0)
  have h3 := ht _ (tau_dvd_cube 1)
  have h4 := ht _ (tau_dvd_cube 2)
  have h5 := ht _ (tau_dvd_cube 3)
  norm_num [sum_range_succ, Function.iterate_succ_apply', h1] at h2 h3 h4 h5 ⊢
  norm_num [h2, h3, h4, h5]

lemma local_six (x : Seq) (i : ℤ) :
    coeff 6 (localSeries x i) =
      2 * (-coeff 6 (g x 1 i)) + (-coeff 6 (g x 2 i)) + (-1 / 6) +
      (-4) * (3 + 5 * pair x 1 (i - 1) + 2 * pair x 5 (i - 5) + pair x 7 (i - 7)) +
      (5 / 2 + 5 * pair x 2 (i - 2) + 2 * pair x 10 (i - 10) + pair x 14 (i - 14)) := by
  norm_num [localSeries, K_six, subst_T_six, K_one, g_one, K_two, g_two]
  ring

theorem S_six_R (h : Periodic (pair x 1) (p : ℤ)) :
    S x p 6 = rowSix x p := by
  simp only [S, local_six, block_add, block_smul, block_pair h, log6_block h, block_const,
    rowSix, corr_single, corr_double]
  norm_num
  ring

lemma subst_T_seven (f : PowerSeries ℚ) :
    coeff 7 (f.subst (T X)) = 5 * coeff 1 f - 4 * coeff 2 f := by
  rw [coeff_subst_range T_const]
  have h : constantCoeff ((1 + X : PowerSeries ℚ)^2) = 1 := by simp
  norm_num [sum_range_succ, T, mul_pow, ← pow_mul, coeff_X_pow_mul', coeff_one,
    coeff_one_pow, coeff_four_inv h,
    coeff_one_inv (show constantCoeff ((1 + X : PowerSeries ℚ)^4) = 1 by simp)]
  norm_num [sq, coeff_four_mul, coeff_two_mul, coeff_one_mul, coeff_X, coeff_one, coeff_three_mul]
  ring

lemma K_seven : coeff 7 K = 52 / 63 := by
  rw [K, coeff_mk]
  have h1 : coeff 7 (logOf (1 + T X)) = 7 := by
    norm_num [logOf_eq, subst_T_seven]
  have ht (f : PowerSeries ℚ) (hf : X ^ 3 ∣ f) :
      coeff 7 (logOf (1 + T f)) = 0 := by
    obtain ⟨b, rfl⟩ := hf
    rw [logOf_eq, add_sub_cancel_left, coeff_subst_range (by simp [T] :
      constantCoeff (T (X ^ 3 * b)) = 0)]
    norm_num [sum_range_succ, T, mul_pow, ← pow_mul, mul_assoc, coeff_X_pow_mul']
  have h2 := ht _ (tau_dvd_cube 0)
  have h3 := ht _ (tau_dvd_cube 1)
  have h4 := ht _ (tau_dvd_cube 2)
  have h5 := ht _ (tau_dvd_cube 3)
  have h6 := ht _ (tau_dvd_cube 4)
  norm_num [sum_range_succ, Function.iterate_succ_apply', h1] at h2 h3 h4 h5 h6 ⊢
  norm_num [h2, h3, h4, h5, h6]

lemma local_seven (x : Seq) (i : ℤ) :
    coeff 7 (localSeries x i) =
      2 * (-coeff 7 (g x 1 i)) + (-coeff 7 (g x 2 i)) + 1 / 7 +
      5 * (3 + 5 * pair x 1 (i - 1) + 2 * pair x 5 (i - 5) + pair x 7 (i - 7)) +
      (-4) * (5 / 2 + 5 * pair x 2 (i - 2) + 2 * pair x 10 (i - 10) + pair x 14 (i - 14)) := by
  norm_num [localSeries, K_seven, subst_T_seven, K_one, g_one, K_two, g_two]
  ring

theorem S_seven_R (h : Periodic (pair x 1) (p : ℤ)) :
    S x p 7 = rowSeven x p := by
  simp only [S, local_seven, block_add, block_smul, block_pair h, log7_block h, block_const,
    rowSeven, corr_single, corr_double]
  norm_num
  ring

end JSR.Gap

