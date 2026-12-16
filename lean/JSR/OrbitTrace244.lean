import JSR.BaseDecimationSeries
import JSR.OrbitTraceFormula

/-! # The degree-seven term from the orbit traces of 244

Each truncated polynomial is checked by an explicit multiple of the eighth
power. The calculation uses the characteristic equation and the two traces
without the degree-six and degree-seven correlation formulas.
-/

noncomputable section
namespace JSR.Gap.Orbit

open PowerSeries

/-- Nonconstant part of the product of the two traces divided by (1+X)^5. -/
def u : Series := 3*X^3 - 6*X^4 + 8*X^5 - 5*X^6 - 10*X^7

/-- Correction from the determinant of a spacing-two orbit. -/
def v : Series := X^5 - 2*X^6 + X^7

/-- The smaller parameter through degree seven. -/
def w : Series := X^3 - 2*X^4 + 3*X^5 - 4*X^6 + 5*X^7

lemma trace_product : jet (T₁ X * T₂ X) = jet ((1+X)^5 * (1+u)) := by
  apply jet_eq.mpr
  refine ⟨47 + 116*X + 117*X^2 + 55*X^3 + 10*X^4, ?_⟩
  unfold T₁ T₂ u
  ring

private lemma log_pow {f : Series} (hf : constantCoeff f = 1) (n : ℕ) :
    logOf (f^n) = n * logOf f := by
  induction n with
  | zero => simp [logOf_eq]
  | succ n ih =>
    rw [pow_succ, log_mul (by simp [hf]) hf, ih, Nat.cast_succ, add_mul, one_mul]

lemma jet_log_traces :
    2 * (jet (logOf (T₁ X)) + jet (logOf (T₂ X))) =
      10 * jet (logOf (1+X)) + 2 * jet u - jet u ^ 2 := by
  have hu : X^3 ∣ u := by
    refine ⟨3 - 6*X + 8*X^2 - 5*X^3 - 10*X^4, ?_⟩
    unfold u
    ring
  have hl := jet_log (by simp [T₁,T₂]) (by simp [u]) trace_product
  rw [log_mul (show constantCoeff (T₁ X : Series) = 1 by simp [T₁]) (by simp [T₂]),
    log_mul (show constantCoeff ((1+X)^5 : Series) = 1 by simp) (by simp [u]),
    log_pow (by simp), map_add, map_add, jet_log_cubic hu] at hl
  have hhalf : 2 * jet (C (1/2 : ℚ)) = 1 := by
    rw [two_mul, ← map_add, ← map_add]
    norm_num
  rw [hl, map_sub, map_mul, map_mul, map_pow]
  rw [map_natCast]
  norm_num
  linear_combination - jet u ^ 2 * hhalf

lemma jet_det_correction : jet (X^5 * (T₂ X)⁻¹ ^ 2) = jet v := by
  have hc : constantCoeff (T₂ X : Series) = 1 := by simp [T₂]
  have h := PowerSeries.mul_inv_cancel _ (by simp [hc] : constantCoeff (T₂ X : Series) ≠ 0)
  apply (jet_unit (show constantCoeff ((T₂ X)^2 : Series) = 1 by simp [hc])).mul_left_cancel
  rw [← map_mul, ← map_mul, mul_left_comm, ← mul_pow, h, one_pow, mul_one]
  apply jet_eq.mpr
  refine ⟨2 - X^3, ?_⟩
  unfold T₂ v
  ring

lemma jet_tau : jet (T X) = jet w := by
  have hc : constantCoeff ((1+X)^2 : Series) = 1 := by simp
  apply (jet_unit hc).mul_left_cancel
  rw [← map_mul, ← map_mul, T, mul_left_comm, PowerSeries.mul_inv_cancel _ (by simp [hc]),
    mul_one]
  apply jet_eq.mpr
  refine ⟨-6 - 5*X, ?_⟩
  unfold w
  ring

private lemma cancellation :
    jet (u^2 - 2*u - 2*v + 6*w + w^2) = jet (8 * X^7) := by
  apply jet_eq.mpr
  refine ⟨94 - 146*X + 99*X^2 - 4*X^3 - 89*X^4 + 60*X^5 + 125*X^6, ?_⟩
  unfold u v w
  ring

/-- The ten-edge series is the analytic deficit over one full sign
period divided by two. -/
theorem half_period_series {t : ℝ} (ht : 0 < t) (hu : t < 1 / 5) :
    HasSum (fun n => ((coeff n deficit : ℚ) : ℝ) * t^n) (Path.D t word244 20 / 2) := by
  have h := (period_series_iff word244 20 _).mpr rfl t ht hu
  simpa only [ten_eq_half, Rat.cast_mul, Rat.cast_inv, Rat.cast_ofNat, div_eq_mul_inv,
    mul_right_comm _ (2 : ℝ)⁻¹] using h.mul_right (2 : ℝ)⁻¹

/-- The period sum on ten edges is congruent to 8 X^7 modulo X^8. -/
theorem deficit_244 : jet deficit = jet (8*X^7) := by
  rw [trace_formula, jet_log_traces, jet_det_correction, jet_tau, ← cancellation]
  simp only [map_add, map_sub, map_mul, map_ofNat, map_pow]
  ring

end JSR.Gap.Orbit

namespace JSR.Gap

open Orbit PowerSeries

/-- Coefficients for the short antiperiod, computed by the orbit traces. -/
theorem coeff_word244_trace :
    S word244 10 1 = 0 ∧ S word244 10 2 = 0 ∧ S word244 10 3 = 0 ∧ S word244 10 4 = 0 ∧
    S word244 10 5 = 0 ∧ S word244 10 6 = 0 ∧ S word244 10 7 = 8 := by
  have h (n : ℕ) (hn : n < 8) := (coeff_deficit n).symm.trans (jet_ext.mp deficit_244 n hn)
  norm_num [h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide),
    h 5 (by decide), h 6 (by decide), h 7 (by decide), coeff_X_pow]

end JSR.Gap
