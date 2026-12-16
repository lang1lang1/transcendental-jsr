import JSR.OrbitTrace
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span

/-! # The characteristic equation modulo the eighth power

The term quadratic in the determinant drops out as soon as the determinant
has order at least four. Substitution of a series of order at least three
only involves the first two positive powers.
-/

noncomputable section
namespace JSR.Gap.Orbit

open PowerSeries Finset

abbrev Jet := Series ⧸ Ideal.span ({X ^ 8} : Set Series)

def jet : Series →+* Jet := Ideal.Quotient.mk _

lemma jet_eq {f g : Series} : jet f = jet g ↔ X ^ 8 ∣ f - g :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

lemma jet_zero {f : Series} : jet f = 0 ↔ X ^ 8 ∣ f :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

lemma jet_ext {f g : Series} : jet f = jet g ↔ ∀ n < 8, coeff n f = coeff n g := by
  simp only [jet_eq, X_pow_dvd_iff, map_sub, sub_eq_zero]

lemma jet_log {f g : Series} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (he : jet f = jet g) : jet (logOf f) = jet (logOf g) :=
  jet_ext.mpr fun _ hn => coeff_log_congr hf hg
    ((pow_dvd_pow _ (by omega)).trans (jet_eq.mp he))

lemma jet_unit {f : Series} (hf : constantCoeff f = 1) : IsUnit (jet f) :=
  (isUnit_iff_constantCoeff.mpr (by simp [hf])).map jet

/-- Substitution at a cubic-order parameter. -/
lemma jet_subst {v : Series} (hv : X ^ 3 ∣ v) {f : Series} (hf : constantCoeff f = 0) :
    jet (f.subst v) = jet (C (coeff 1 f) * v + C (coeff 2 f) * v^2) := by
  have h : X ∣ v := (dvd_pow_self _ (by decide : 3 ≠ 0)).trans hv
  refine jet_ext.mpr fun n hn => ?_
  rw [coeff_subst_range (X_dvd_iff.mp h)]
  let a := fun d => coeff d f * coeff n (v^d)
  have bound (m : ℕ) (hm : m = n+1 ∨ m = 3) :
      ∑ d ∈ range m, a d = ∑ d ∈ range (n+3), a d := by
    refine sum_subset (range_mono (by omega)) fun d _ hd => ?_
    rw [mem_range] at hd
    refine mul_eq_zero_of_right _ (X_pow_dvd_iff.mp
      (show X ^ (3*d) ∣ v^d by rw [pow_mul]; exact pow_dvd_pow_of_dvd hv d) n (by omega))
  rw [(bound _ (.inl rfl)).trans (bound 3 (.inr rfl)).symm]
  simp [a, sum_range_succ, coeff_zero_eq_constantCoeff_apply, hf, coeff_C_mul]

theorem jet_log_cubic {v : Series} (hv : X ^ 3 ∣ v) :
    jet (logOf (1+v)) = jet (v - C (1/2 : ℚ) * v^2) := by
  rw [logOf_eq, add_sub_cancel_left, jet_subst hv constantCoeff_log]
  norm_num [coeff_log, sub_eq_add_neg]

/-- The logarithm of the root with constant coefficient one is congruent
to log(trace) minus determinant divided by the square of the trace. -/
theorem log_of_characteristic {z tr θ : Series} (hz : constantCoeff z = 1)
    (ht : constantCoeff tr = 1) (hθ : X^4 ∣ θ) (he : z^2 - tr*z + θ = 0) :
    jet (logOf z) = jet (logOf tr) - jet (θ * tr⁻¹ ^ 2) := by
  have hθ₀ := X_dvd_iff.mp ((dvd_pow_self _ (by decide : 4 ≠ 0)).trans hθ)
  have hθ₂ : jet (θ^2) = 0 := jet_zero.mpr (by
    simpa only [← pow_mul] using pow_dvd_pow_of_dvd hθ 2)
  have ht' := PowerSeries.mul_inv_cancel tr (by simp [ht])
  let u := -(θ * tr⁻¹ ^ 2)
  let z' := tr * (1+u)
  have hu : X^3 ∣ u :=
    dvd_neg.mpr (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by decide : 3 ≤ 4)).trans hθ) _)
  have hu₀ : constantCoeff (1+u) = 1 := by simp [u,hθ₀]
  have hz' : constantCoeff z' = 1 := by simp [z',ht,hu₀]
  have he' : jet (z'^2 - tr*z' + θ) = 0 := by
    have eq : z' = tr - θ * tr⁻¹ := by
      unfold z' u
      linear_combination - θ * tr⁻¹ * ht'
    have aux : z'^2 - tr*z' + θ = θ^2 * tr⁻¹ ^ 2 := by
      rw [eq]
      linear_combination - θ * ht'
    rw [aux, map_mul, hθ₂, zero_mul]
  have hroot : jet z = jet z' := by
    have hunit := jet_unit (show constantCoeff (z+z'-tr) = 1 by simp [hz,hz',ht])
    apply hunit.mul_left_cancel
    rw [← sub_eq_zero, ← mul_sub, ← map_sub, ← map_mul,
      show (z+z'-tr)*(z-z') = (z^2-tr*z+θ) - (z'^2-tr*z'+θ) by ring, map_sub, he,
      map_zero, he', sub_zero]
  have hu₂ : jet (u^2) = 0 := by rw [show u^2 = θ^2 * (tr⁻¹ ^ 2)^2 by unfold u; ring,
    map_mul, hθ₂, zero_mul]
  rw [jet_log hz hz' hroot]
  unfold z'
  rw [log_mul ht hu₀, map_add, jet_log_cubic hu, map_sub, map_mul, hu₂, mul_zero, sub_zero]
  rw [show jet u = -jet (θ * tr⁻¹ ^ 2) from map_neg _ _, sub_eq_add_neg]

end JSR.Gap.Orbit
