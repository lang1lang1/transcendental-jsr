import JSR.High
import Mathlib.RingTheory.PowerSeries.WellKnown

/-! Composition expansion for the logarithm and the negative powers of path ratios. -/

open Finset PowerSeries
noncomputable section
namespace JSR.Gap

lemma coeff_subst_path (f : PowerSeries ℚ) (a : ℚ) (r : PowerSeries ℚ) (n : ℕ) :
    coeff (n+1) (f.subst (X * (C a * r))) =
      ∑ d ∈ range (n+1), coeff (d+1) f * (a ^ (d+1) * coeff (n-d) (r ^ (d+1))) := by
  rw [coeff_subst_range (by simp), sum_range_succ']
  simp only [pow_zero, coeff_one, Nat.succ_ne_zero, ite_false, mul_zero, add_zero]
  apply sum_congr rfl
  intro d hd
  rw [mul_pow, coeff_X_pow_mul', ite_eq_left (Nat.succ_le_succ (Nat.le_of_lt_succ (mem_range.mp hd))),
    Nat.add_sub_add_right, mul_pow, ← map_pow, coeff_C_mul]

/-- Each step chooses the next positive part d+1 of the composition.
The remaining degree is n-d and the new reciprocal exponent is d+1. -/
theorem inverse_step (x : Seq) (j i : ℤ) (m k n : ℕ) :
    coeff (n+1) ((ratio x j (m+1) i)⁻¹ ^ (k+1)) =
      ∑ d ∈ range (n+1), (Nat.choose (k + (d+1)) k : ℚ) *
        (pair x j (i-j) ^ (d+1) * coeff (n-d) ((ratio x j m (i-j))⁻¹ ^ (d+1))) := by
  let a := X * (C (pair x j (i-j)) * (ratio x j m (i-j))⁻¹)
  have ha : constantCoeff a = 0 := by simp [a]
  have hs := HasSubst.of_constantCoeff_zero' ha
  have he : ((1 - a)⁻¹ : PowerSeries ℚ) ^ (k+1) =
      (mk fun n => (Nat.choose (k+n) k : ℚ)).subst a := by
    rw [PowerSeries.inv_pow, PowerSeries.inv_eq_iff_mul_eq_one (by simp [ha])]
    have h := congrArg (substAlgHom hs) (mk_add_choose_mul_one_sub_pow_eq_one ℚ k)
    rw [map_mul, map_pow, map_sub, map_one, substAlgHom_X, coe_substAlgHom] at h
    exact h
  rw [ratio, he, coeff_subst_path]
  simp only [coeff_mk]

theorem inverse_zero (x : Seq) (j i : ℤ) (m k : ℕ) :
    coeff 0 ((ratio x j m i)⁻¹ ^ k) = 1 := by
  simp [coeff_zero_eq_constantCoeff_apply, ratio_const]

/-- The first part has weight 1/(d+1), from the logarithm series. -/
theorem log_step (x : Seq) (j i : ℤ) (n : ℕ) :
    -coeff (n+1) (g x j i) =
      ∑ d ∈ range (n+1), (1 / ((d : ℚ) + 1)) *
        (pair x j (i-j) ^ (d+1) * coeff (n-d) ((ratio x j n (i-j))⁻¹ ^ (d+1))) := by
  rw [g, coeff_mk, ratio, logOf_eq, sub_right_comm, sub_self, zero_sub, ← mul_neg,
    ← neg_mul, ← map_neg C, coeff_subst_path, ← sum_neg_distrib]
  apply sum_congr rfl
  intro d _
  rw [coeff_log, ite_eq_right (Nat.succ_ne_zero _), Algebra.algebraMap_self_apply, Nat.cast_add,
    Nat.cast_one, neg_pow, pow_succ (-1 : ℚ) (d+1)]
  have he : (-1 : ℚ) ^ (d+1) * (-1 : ℚ) ^ (d+1) = 1 := by
    rw [← mul_pow]; simp
  field_simp
  linear_combination he * (pair x j (i - j) ^ (d+1) *
    coeff (n-d) ((ratio x j n (i-j))⁻¹ ^ (d+1)))

theorem pair_pow (x : Seq) (j i : ℤ) (n : ℕ) :
    pair x j i ^ (n + 2) = pair x j i ^ n := by
  rw [pow_add, pair_sq, mul_one]

end JSR.Gap
