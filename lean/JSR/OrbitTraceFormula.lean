import JSR.OrbitTraceProducts
import JSR.OrbitTraceCongruence

/-! # The two scales of the deficit on the ten-edge period -/

noncomputable section
namespace JSR.Gap.Orbit

open PowerSeries Finset

/-- Sum over ten edges, even though the signs have period twenty. -/
def logs (j : ℤ) : Series := ∑ i ∈ range 10, g word244 j i

def deficit : Series := ∑ i ∈ range 10, localSeries word244 i

lemma coeff_deficit (n : ℕ) : coeff n deficit = S word244 10 n := by
  rw [deficit, map_sum]
  rfl

lemma ten_eq_half (n : ℕ) : coeff n deficit = S word244 20 n / 2 := by
  rw [coeff_deficit, word244_normalization]

lemma logs_one : jet (logs 1) = jet (logOf (T₁ X)) := by
  have he := characteristic word244 1 0 (antiperiodic_edges antiperiodic_word244)
    10 (by decide)
  obtain ⟨ht,hd⟩ := orbit_one (X : Series)
  dsimp only at he
  rw [ht, hd] at he
  have eq := log_of_characteristic (eigen_const ..) (by simp [T₁])
    (dvd_neg.mpr (pow_dvd_pow _ (by decide : 4 ≤ 10))) he
  rw [log_eigen, map_mul, map_neg, jet_zero.mpr (pow_dvd_pow X (by decide : 8 ≤ 10)),
    neg_zero, zero_mul, sub_zero] at eq
  simpa only [logs, mul_one, zero_add] using eq

lemma log_two_orbit {i : ℤ} (hi : i = 0 ∨ i = 1) :
    jet (logOf (eigen word244 2 i 5)) =
      jet (logOf (T₂ X)) + jet (X^5 * (T₂ X)⁻¹ ^ 2) := by
  have he := characteristic word244 2 i (antiperiodic_edges antiperiodic_word244) 5 (by decide)
  obtain ⟨ht,hd⟩ := orbit_two (X : Series) hi
  dsimp only at he
  rw [ht,hd] at he
  have eq := log_of_characteristic (eigen_const ..) (by simp [T₂])
    (dvd_neg.mpr (pow_dvd_pow _ (by decide : 4 ≤ 5))) he
  rwa [neg_mul, map_neg, sub_neg_eq_add] at eq

lemma logs_two : jet (logs 2) =
    2 * (jet (logOf (T₂ X)) + jet (X^5 * (T₂ X)⁻¹ ^ 2)) := by
  have eq : logs 2 = logOf (eigen word244 2 0 5) + logOf (eigen word244 2 1 5) := by
    rw [log_eigen, log_eigen]
    norm_num [logs, sum_range_succ]
    ring
  rw [eq, map_add, log_two_orbit (.inl rfl), log_two_orbit (.inr rfl), two_mul]

private lemma K_scale : jet (3 * K) = jet (logOf (1+X) + K.subst (T X)) := by
  refine jet_ext.mpr fun n hn => ?_
  interval_cases n
  · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      map_add, map_mul, K_zero, mul_zero, constantCoeff_logOf (by simp), zero_add,
      constantCoeff_eq, constantCoeff_subst_eq_zero T_const _ K_zero]
  all_goals norm_num [K_one, K_two, K_three, K_four, K_five, K_six, K_seven,
    subst_T_low _ 1 (by decide) (by decide), subst_T_low _ 2 (by decide) (by decide),
    subst_T_three, subst_T_four, subst_T_five, subst_T_six, subst_T_seven]

/-- All terms at the smaller scale, including the coordinate correction
from the larger scale. -/
def reduced : Series := 90*K - 5*logs 1 - 2*logs 5 - logs 7

lemma separate_scales :
    jet deficit = jet (10 * logOf (1+X) - 2 * logs 1 - logs 2 + reduced.subst (T X)) := by
  have hs := HasSubst.of_constantCoeff_zero' T_const
  have h : deficit = 10 * (3*K) - 2 * logs 1 - logs 2 +
      (80*K - 5*logs 1 - 2*logs 5 - logs 7).subst (T X) := by
    unfold deficit logs localSeries
    simp only [← coe_substAlgHom hs, ← map_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      sum_const, card_range, nsmul_eq_mul, Nat.cast_ofNat]
    simp only [map_sub, map_add, map_mul, map_ofNat]
    ring
  rw [h, map_add jet, map_sub jet, map_sub jet, map_mul jet, K_scale]
  unfold reduced
  simp only [← coe_substAlgHom hs, map_add, map_sub, map_mul, map_ofNat]
  ring

lemma coeff_logs_one (j : ℤ) : coeff 1 (logs j) = -R word244 10 j := by
  rw [logs, map_sum]
  simp only [g_one, sum_neg_distrib]
  exact congrArg Neg.neg (block_pair (antiperiodic_edges antiperiodic_word244) j j)

lemma coeff_logs_two (j : ℤ) : coeff 2 (logs j) = -R word244 10 (2*j) - 5 := by
  rw [logs, map_sum]
  simp only [g_two, sum_sub_distrib, sum_neg_distrib, sum_const, card_range, nsmul_eq_mul]
  have he := block_pair (antiperiodic_edges antiperiodic_word244) (2*j) (2*j)
  unfold block at he
  rw [he]
  norm_num

theorem reduced_coeffs : constantCoeff reduced = 0 ∧ coeff 1 reduced = 6 ∧ coeff 2 reduced = 1 := by
  have hg (j : ℤ) : constantCoeff (logs j) = 0 := by
    rw [logs, map_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [← coeff_zero_eq_constantCoeff_apply, g, coeff_mk,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_logOf (ratio_const ..)]
  obtain ⟨h1,h2,h5,h7,h10,h14⟩ := correlations_word244
  norm_num [reduced, hg, K_zero, K_one, K_two, coeff_logs_one, coeff_logs_two,
    h1, h2, h5, h7, h10, h14]

/-- Ten-site trace formula before expanding the two rational factors. -/
theorem trace_formula : jet deficit =
    10 * jet (logOf (1+X)) - 2 * (jet (logOf (T₁ X)) + jet (logOf (T₂ X))) -
      2 * jet (X^5 * (T₂ X)⁻¹ ^ 2) + 6 * jet (T X) + jet (T X) ^ 2 := by
  obtain ⟨hc,h1,h2⟩ := reduced_coeffs
  have hr : jet (reduced.subst (T X)) = jet (6 * T X + (T X)^2) := by
    rw [jet_subst (show X^3 ∣ T X from dvd_mul_right ..) hc, h1, h2, map_ofNat,
      map_one, one_mul]
  rw [separate_scales, map_add, hr, map_sub, map_sub, map_mul jet 10, map_mul jet 2,
    logs_one, logs_two]
  simp only [map_ofNat, map_add, map_mul, map_pow]
  ring

end JSR.Gap.Orbit
