import JSR.Quartic

/-! # The fifth logarithmic coefficient -/

noncomputable section

namespace JSR.Gap

open PowerSeries Finset Function

variable {x : Seq} {p : ℕ}

lemma coeff_five_mul (f g : PowerSeries ℚ) :
    coeff 5 (f * g) = constantCoeff f * coeff 5 g + coeff 1 f * coeff 4 g +
      coeff 2 f * coeff 3 g + coeff 3 f * coeff 2 g + coeff 4 f * coeff 1 g +
      coeff 5 f * constantCoeff g := by
  have h : antidiagonal 5 = {(0, 5), (1, 4), (2, 3), (3, 2), (4, 1), (5, 0)} := by rfl
  rw [coeff_mul, h]
  simp [coeff_zero_eq_constantCoeff_apply, add_assoc]

lemma coeff_five_logOf {f : PowerSeries ℚ} (hf : constantCoeff f = 1) :
    coeff 5 (logOf f) = coeff 5 f - coeff 1 f * coeff 4 f - coeff 2 f * coeff 3 f +
      coeff 1 f ^ 2 * coeff 3 f + coeff 1 f * coeff 2 f ^ 2 -
      coeff 1 f ^ 3 * coeff 2 f + coeff 1 f ^ 5 / 5 := by
  rw [logOf_eq, coeff_subst_range (by simp [hf] : constantCoeff (f - 1) = 0)]
  norm_num [sum_range_succ, coeff_one, pow_succ, coeff_five_mul, coeff_four_mul,
    coeff_three_mul, coeff_two_mul, coeff_one_mul, hf]
  ring

lemma coeff_four_inv {f : PowerSeries ℚ} (hf : constantCoeff f = 1) :
    coeff 4 (f⁻¹) = coeff 1 f ^ 4 - 3 * coeff 1 f ^ 2 * coeff 2 f +
      2 * coeff 1 f * coeff 3 f + coeff 2 f ^ 2 - coeff 4 f := by
  have h := congrArg (coeff 4) (PowerSeries.mul_inv_cancel f (by simp [hf]))
  rw [coeff_four_mul, hf, constantCoeff_inv, hf, coeff_one_inv hf, coeff_two_inv hf,
    coeff_three_inv hf, coeff_one] at h
  norm_num at h
  linarith

lemma ratio_inv_four (x : Seq) (j : ℤ) (n : ℕ) (i : ℤ) :
    coeff 4 ((ratio x j (n + 4) i)⁻¹) =
      4 + 5 * pair x j (i - j) * pair x j (i - j - j) +
      2 * pair x j (i - j - j) * pair x j (i - j - j - j) +
      2 * pair x j (i - j) * pair x j (i - j - j - j) +
      pair x j (i - j) * pair x j (i - j - j) * pair x j (i - j - j - j) *
        pair x j (i - j - j - j - j) := by
  rw [coeff_four_inv (ratio_const ..), ratio_one, ratio_two, ratio_three, ratio_four,
      show (4 : ℕ) = 2 * 2 by decide, pow_mul, neg_sq, neg_sq, mul_pow,
      pair_sq, pair_sq]
  have he := pair_sq x j (i - j)
  linear_combination 2 * (1 + pair x j (i - j - j) * pair x j (i - j - j - j)) * he

def splitPair (x : Seq) (j k d i : ℤ) : ℚ := pair x j i * pair x k (i + d)

def splitSum (x : Seq) (p : ℕ) (j k d : ℤ) : ℚ := block p (splitPair x j k d)

lemma g_five (x : Seq) (j i : ℤ) :
    coeff 5 (g x j i) = -(31 / 5 * pair x j (i - j) + 4 * pair x j (i - 2 * j) +
      3 * pair x j (i - 3 * j) + 6 * pair x (3 * j) (i - 3 * j) +
      pair x (3 * j) (i - 4 * j) + pair x (5 * j) (i - 5 * j) +
      2 * splitPair x j (2 * j) (2 * j) (i - 4 * j) +
      2 * splitPair x (2 * j) j (3 * j) (i - 4 * j)) := by
  have he (k : ℤ) : pair x (2 * j) (k - 2 * j) =
      pair x j (k - j - j) * pair x j (k - j) := by
    rw [show k - 2 * j = k - j - j by ring, two_mul, ← pair_chain, sub_add_cancel]
  have ht (k : ℤ) : pair x (3 * j) (k - 3 * j) =
      pair x j (k - j - j - j) * (pair x j (k - j - j) * pair x j (k - j)) := by
    rw [← he, show 3 * j = j + 2 * j by ring, ← pair_chain,
      show k - (j + 2 * j) + j = k - 2 * j by ring, show k - (j + 2 * j) = k - j - j - j by ring]
  have hu : pair x (5 * j) (i - 5 * j) =
      pair x j (i - j - j - j - j - j) * pair x j (i - j - j - j - j) *
      (pair x j (i - j - j - j) * (pair x j (i - j - j) * pair x j (i - j))) := by
    rw [← ht, show 5 * j = 2 * j + 3 * j by ring, ← pair_chain,
      show i - (2 * j + 3 * j) + 2 * j = i - 3 * j by ring,
      show i - (2 * j + 3 * j) = i - j - j - j - 2 * j by ring, he]
  have hl : splitPair x j (2 * j) (2 * j) (i - 4 * j) =
      pair x j (i - j - j - j - j) * (pair x j (i - j - j) * pair x j (i - j)) := by
    rw [splitPair, show i - 4 * j + 2 * j = i - 2 * j by ring, he,
      show i - 4 * j = i - j - j - j - j by ring]
  have hr : splitPair x (2 * j) j (3 * j) (i - 4 * j) =
      pair x j (i - j - j - j - j) * pair x j (i - j - j - j) * pair x j (i - j) := by
    rw [splitPair, show i - 4 * j + 3 * j = i - j by ring,
      show i - 4 * j = i - j - j - 2 * j by ring, he]
  rw [g, coeff_mk, coeff_five_logOf (ratio_const ..), ratio_one, ratio_two, ratio_three,
    ratio_four, ratio, map_sub, coeff_one, coeff_five_mul, hl, hr, hu, ht,
    show i - 4 * j = i - j - 3 * j by ring, ht, show i - 2 * j = i - j - j by ring,
    show i - 3 * j = i - j - j - j by ring]
  norm_num [coeff_X, coeff_C_mul, ratio_inv_four]
  generalize ha : pair x j (i - j) = a
  generalize hb : pair x j (i - j - j) = b
  generalize hc : pair x j (i - j - j - j) = c
  generalize hd : pair x j (i - j - j - j - j) = d
  have ha2 := pair_sq x j (i - j)
  have hb2 := pair_sq x j (i - j - j)
  rw [ha] at ha2
  rw [hb] at hb2
  linear_combination -(2 * b + 2 * c + b * c * d + b * (1 + b * c) +
    a * (1 + b * c) + a * b ^ 2 + (a ^ 2 + 1) * b + (a ^ 2 + 1) * a / 5) * ha2 -
    (c + a) * hb2

lemma subst_T_five (f : PowerSeries ℚ) :
    coeff 5 (f.subst (T X)) = 3 * coeff 1 f := by
  rw [coeff_subst_range T_const]
  norm_num [sum_range_succ, T, mul_pow, ← pow_mul, coeff_X_pow_mul', coeff_one,
    coeff_two_inv (show constantCoeff ((1 + X : PowerSeries ℚ) ^ 2) = 1 by simp),
    coeff_one_pow, coeff_X, sq, coeff_two_mul, coeff_one_mul,
    coeff_two_inv (show constantCoeff ((1 + X : PowerSeries ℚ)) = 1 by simp),
    coeff_one_inv (show constantCoeff ((1 + X : PowerSeries ℚ)) = 1 by simp)]
  ring

lemma K_five : coeff 5 K = 2 / 5 := by
  rw [K, coeff_mk]
  have h1 : coeff 5 (logOf (1 + T X)) = 3 := by
    simp [logOf_eq, subst_T_five]
  have ht (f : PowerSeries ℚ) (hf : X ^ 3 ∣ f) :
      coeff 5 (logOf (1 + T f)) = 0 := by
    obtain ⟨b, rfl⟩ := hf
    rw [logOf_eq, add_sub_cancel_left, coeff_subst_range (by simp [T] :
      constantCoeff (T (X ^ 3 * b)) = 0)]
    norm_num [sum_range_succ, T, mul_pow, ← pow_mul, mul_assoc, coeff_X_pow_mul']
  have hd (n : ℕ) : X ^ 3 ∣ T^[n + 1] X := by
    induction n with
    | zero => exact dvd_mul_right _ _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact dvd_mul_of_dvd_left (dvd_pow ih (by decide : 3 ≠ 0)) _
  have h2 := ht _ (hd 0)
  have h3 := ht _ (hd 1)
  have h4 := ht _ (hd 2)
  norm_num [sum_range_succ, Function.iterate_succ_apply', h1] at h2 h3 h4 ⊢
  norm_num [h2, h3, h4]

lemma block_splitPair (h : Periodic (pair x 1) (p : ℤ)) (j k d a : ℤ) :
    block p (fun i => splitPair x j k d (i - a)) = splitSum x p j k d := by
  have hf : Periodic (splitPair x j k d) (p : ℤ) :=
    (periodic_pair h j).mul ((periodic_pair h k).add_const d)
  simpa only [sub_eq_add_neg, splitSum] using block_shift hf (-a)

lemma local_five (x : Seq) (i : ℤ) :
    coeff 5 (localSeries x i) = 46 / 5 +
      2 * (31 / 5 * pair x 1 (i - 1) + 4 * pair x 1 (i - 2) + 3 * pair x 1 (i - 3) +
        6 * pair x 3 (i - 3) + pair x 3 (i - 4) + pair x 5 (i - 5) +
        2 * splitPair x 1 2 2 (i - 4) + 2 * splitPair x 2 1 3 (i - 4)) +
      (31 / 5 * pair x 2 (i - 2) + 4 * pair x 2 (i - 4) + 3 * pair x 2 (i - 6) +
        6 * pair x 6 (i - 6) + pair x 6 (i - 8) + pair x 10 (i - 10) +
        2 * splitPair x 2 4 4 (i - 8) + 2 * splitPair x 4 2 6 (i - 8)) +
      3 * (5 * pair x 1 (i - 1) + 2 * pair x 5 (i - 5) + pair x 7 (i - 7)) := by
  norm_num [localSeries, K_five, g_five, subst_T_five, K_one, g_one]
  ring

theorem S_five_R (h : Periodic (pair x 1) (p : ℤ)) :
    S x p 5 = 46 / 5 * p + 207 / 5 * R x p 1 + 66 / 5 * R x p 2 + 14 * R x p 3 +
      8 * R x p 5 + 7 * R x p 6 + 3 * R x p 7 + R x p 10 +
      4 * splitSum x p 1 2 2 + 4 * splitSum x p 2 1 3 +
      2 * splitSum x p 2 4 4 + 2 * splitSum x p 4 2 6 := by
  simp only [S, local_five, block_add, block_smul, block_pair h, block_splitPair h, block_const]
  ring

end JSR.Gap
