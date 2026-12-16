import JSR.Auxiliary
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Lower bounds for auxiliary values

Homogenization of the auxiliary polynomial clears both denominators with
one common multiplier. Its house bounds every factor of the field norm
other than the distinguished embedding.
-/

noncomputable section
open NumberField

namespace JSR.Boettcher

variable {D : ℕ} {K : Type*} [Field K] [NumberField K]

def mass (a : Box D → ℤ) : ℝ := ∑ i, |(a i : ℝ)|

theorem mass_nonneg (a : Box D → ℤ) : 0 ≤ mass a :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

def homogeneous (a : Box D → ℤ) (t x y : K) : K :=
  ∑ i, (a i : K) * t ^ (2 * D - i.1.val - i.2.val) * x ^ i.1.val * y ^ i.2.val

omit [NumberField K] in
theorem homogeneous_integral (a : Box D → ℤ) {t x y : K}
    (ht : IsIntegral ℤ t) (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) :
    IsIntegral ℤ (homogeneous a t x y) := by
  apply IsIntegral.sum
  exact fun _ _ => (((isIntegral_intCast _).mul (ht.pow _)).mul (hx.pow _)).mul (hy.pow _)

theorem homogeneous_map (a : Box D → ℤ) (σ : K →+* ℂ) {t x y : K} {u v : ℂ}
    (hx : σ x = σ t * u) (hy : σ y = σ t * v) :
    σ (homogeneous a t x y) = σ t ^ (2 * D) * aux a u v := by
  rw [homogeneous, map_sum, aux, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : σ t ^ (2 * D) = σ t ^ (2 * D - i.1.val - i.2.val) *
      σ t ^ i.1.val * σ t ^ i.2.val := by
    rw [← pow_add, ← pow_add, show 2 * D - i.1.val - i.2.val + i.1.val + i.2.val = 2 * D
      by omega]
  simp only [map_mul, map_intCast, map_pow, hx, hy, mul_pow]
  rw [h]
  ring

theorem house_homogeneous_le (a : Box D → ℤ) {t x y : K} {R : ℝ}
    (ht : house t ≤ R) (hx : house x ≤ R) (hy : house y ≤ R) :
    house (homogeneous a t x y) ≤ mass a * R ^ (2 * D) := by
  unfold homogeneous mass
  rw [Finset.sum_mul]
  refine (house_sum_le_sum_house _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hR := (house_nonneg t).trans ht
  have h : R ^ (2 * D) = R ^ (2 * D - i.1.val - i.2.val) *
      R ^ i.1.val * R ^ i.2.val := by
    rw [← pow_add, ← pow_add, show 2 * D - i.1.val - i.2.val + i.1.val + i.2.val = 2 * D
      by omega]
  rw [h, ← mul_assoc, ← mul_assoc]
  apply (house_mul_le _ _).trans
  refine mul_le_mul ?_ ?_ (house_nonneg _) (by positivity)
  · apply (house_mul_le _ _).trans
    refine mul_le_mul ?_ ?_ (house_nonneg _) (by positivity)
    · apply (house_mul_le _ _).trans
      rw [house_intCast, Int.cast_abs, house_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (house_nonneg t) ht _) (abs_nonneg _)
    · rw [house_pow]
      exact pow_le_pow_left₀ (house_nonneg x) hx _
  · rw [house_pow]
    exact pow_le_pow_left₀ (house_nonneg y) hy _

theorem one_le_norm_integral {w : K} (hw : IsIntegral ℤ w) (hne : w ≠ 0) :
    1 ≤ ‖Algebra.norm ℚ w‖ := by
  let x : 𝓞 K := ⟨w, hw⟩
  have hn : Algebra.norm ℤ x ≠ 0 := by
    intro hz
    have h := Algebra.coe_norm_int x
    rw [hz, Int.cast_zero] at h
    exact (Algebra.norm_ne_zero_iff.mpr hne) h.symm
  change 1 ≤ ‖Algebra.norm ℚ (x : K)‖
  rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hn

theorem aux_lower (a : Box D → ℤ) (σ : K →+* ℂ) {t x y : K} {u v : ℂ} {R : ℝ}
    (ht : IsIntegral ℤ t) (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y)
    (ht' : house t ≤ R) (hx' : house x ≤ R) (hy' : house y ≤ R)
    (hu : σ x = σ t * u) (hv : σ y = σ t * v) (ht0 : σ t ≠ 0) (ha : aux a u v ≠ 0) :
    1 ≤ ‖aux a u v‖ * mass a ^ (Module.finrank ℚ K - 1) *
      (R ^ (2 * D)) ^ (Module.finrank ℚ K - 1 + 1) := by
  have hR := (house_nonneg t).trans ht'
  have hm := homogeneous_map a σ hu hv
  have hne : homogeneous a t x y ≠ 0 := by
    intro h
    rw [h, map_zero] at hm
    exact (mul_ne_zero (pow_ne_zero _ ht0) ha) hm.symm
  have hh := (one_le_norm_integral (homogeneous_integral a ht hx hy) hne).trans
    (norm_norm_le_norm_mul_house_pow _ σ)
  rw [hm, norm_mul, norm_pow] at hh
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) ((norm_embedding_le_house _ σ).trans ht') (2 * D)
  have h₂ := pow_le_pow_left₀ (house_nonneg _) (house_homogeneous_le a ht' hx' hy')
    (Module.finrank ℚ K - 1)
  apply hh.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (norm_nonneg (aux a u v))) h₂
    (pow_nonneg (house_nonneg _) _) (by positivity)).trans
  rw [mul_pow, pow_succ _ (Module.finrank ℚ K - 1)]
  exact le_of_eq (by ring)

end JSR.Boettcher
