import JSR.OrbitHeight
import JSR.Problem

/-!
# Transcendence at positive rational arguments

The auxiliary polynomial gives quadratic decay in its degree, whereas
the lower bound in a fixed number field has only linear growth in the
degree. The constants depending on the coefficients are fixed before
taking the iterate to infinity.
-/

noncomputable section
open Filter Topology NumberField IntermediateField

namespace JSR.Boettcher

theorem incompatible_bounds {z C : ℝ} (hz : 0 < z) (hC : 1 ≤ C)
    (hl : ∃ d : ℕ, ∀ (D : ℕ) (a : Box D → ℤ) (n : ℕ),
      beta a z n ≠ 0 → 1 ≤ ‖beta a z n‖ * mass a ^ d * C ^ (3 ^ n * D)) :
    False := by
  let ω := JSR.phi z
  have hω : 1 < ω := JSR.one_lt_phi hz
  obtain ⟨d, hl⟩ := hl
  obtain ⟨D, hD, hD'⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hω).eventually
    (eventually_gt_atTop C)).and (eventually_gt_atTop 0)).exists
  let N := D ^ 2 + 2 * D
  have hpow : C ^ D < ω ^ N := by
    calc
      C ^ D < (ω ^ D) ^ D := pow_lt_pow_left₀ hD (by linarith) hD'.ne'
      _ ≤ ω ^ N := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hω.le (by unfold N; rw [sq]; omega)
  have hc : 0 < C := by linarith
  have hq : 1 < ω ^ N / C ^ D := (one_lt_div (by positivity)).mpr hpow
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hq).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℕ) < 3 by decide))
  obtain ⟨a, _, B, _, hu⟩ := exists_beta_upper D hz
  obtain ⟨n, ⟨hne, hu⟩, hbig⟩ := (hu.and (ht.eventually (eventually_gt_atTop
    (B * mass a ^ d)))).exists
  have hlow := hl D a n hne
  change B * mass a ^ d < (ω ^ N / C ^ D) ^ (3 ^ n : ℕ) at hbig
  rw [div_pow, lt_div_iff₀ (by positivity), ← pow_mul, ← pow_mul, Nat.mul_comm N,
    Nat.mul_comm D] at hbig
  have hm := mass_nonneg a
  have hw : 0 < ω := by linarith
  apply (not_le_of_gt hbig)
  calc
    ω ^ (3 ^ n * N) ≤ ω ^ (3 ^ n * N) * (‖beta a z n‖ * mass a ^ d * C ^ (3 ^ n * D)) :=
      le_mul_of_one_le_right (by positivity) hlow
    _ = (‖beta a z n‖ * ω ^ (3 ^ n * N)) * mass a ^ d * C ^ (3 ^ n * D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu
      (pow_nonneg hm _)) (by positivity)

end JSR.Boettcher

namespace JSR

/-- The normalized Böttcher coordinate of the cubic is transcendental
at every positive rational argument. -/
theorem phi_transcendental {z : ℚ} (hz : 0 < z) : Transcendental ℚ (phi z) := by
  intro h
  let K := ℚ⟮phi z⟯
  let : FiniteDimensional ℚ K := adjoin.finiteDimensional h.isIntegral
  let : NumberField K := NumberField.of_module_finite ℚ K
  let w : K := ⟨phi z, mem_adjoin_simple_self ℚ _⟩
  let σ : K →+* ℂ := Complex.ofRealHom.comp K.val.toRingHom
  obtain ⟨C, hC, hl⟩ := Boettcher.exists_beta_lower hz σ w rfl
  exact Boettcher.incompatible_bounds (show 0 < (z : ℝ) by exact_mod_cast hz) hC hl

/-- Lemma `lem:special` on the domain in the path theorem. -/
theorem specialValues : SpecialValues := fun _ hz => phi_transcendental (by linarith)

theorem target_transcendental {c : ℕ} (hc : 0 < c) : Transcendental ℚ (targetValue c) :=
  target_transcendental_of_special specialValues hc

end JSR
