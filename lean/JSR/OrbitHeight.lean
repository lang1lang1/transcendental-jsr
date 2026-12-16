import JSR.Height

/-!
# Heights along the rational cubic orbit

The rational iterates need not be reduced. Their numerators and denominators
grow at most exponentially in `3 ^ n`. The same bound holds for the three
homogeneous coordinates after clearing the algebraic denominator.
-/

noncomputable section
open NumberField

namespace JSR.Boettcher

theorem exists_orbit_bound {z : ℚ} (hz : 0 < z) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ n : ℕ, ∃ a b : ℤ, 0 < a ∧ 0 < b ∧
      JSR.cubic^[n] z = (a : ℝ) / b ∧ 2 * (a : ℝ) ≤ R ^ (3 ^ n : ℕ) ∧
      2 * (b : ℝ) ≤ R ^ (3 ^ n : ℕ) := by
  have hn := Rat.num_pos.mpr hz
  have hd := z.den_pos
  let R : ℝ := 1 + 2 * z.num + 2 * z.den
  have hn' : (0 : ℝ) < z.num := by positivity
  have hd' : (0 : ℝ) < z.den := by positivity
  have hR : 1 ≤ R := by unfold R; linarith
  refine ⟨R, hR, ?_⟩
  intro n
  induction n with
  | zero =>
    refine ⟨z.num, z.den, hn, by positivity, ?_, ?_, ?_⟩
    · simp [Rat.cast_def]
    · simp only [pow_zero, pow_one, R]
      linarith
    · simp only [pow_zero, pow_one, Int.cast_natCast, R]
      linarith
  | succ n ih =>
    obtain ⟨a, b, ha, hb, he, ha', hb'⟩ := ih
    refine ⟨a ^ 3 + a * b ^ 2, b ^ 3, by positivity, by positivity, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', he, JSR.cubic]
      push_cast
      field_simp
    · rw [pow_succ (3 : ℕ) n, pow_mul]
      push_cast
      have ha₃ := pow_le_pow_left₀ (by positivity) ha' 3
      have hab := mul_le_mul ha' (pow_le_pow_left₀ (by positivity) hb' 2)
        (by positivity) (by positivity)
      nlinarith [pow_nonneg (show 0 ≤ R ^ (3 ^ n : ℕ) by positivity) 3]
    · rw [pow_succ (3 : ℕ) n, pow_mul]
      push_cast
      nlinarith [pow_le_pow_left₀ (by positivity) hb' 3, pow_nonneg (show (0 : ℝ) ≤ b by positivity) 3]

variable {K : Type*} [Field K] [NumberField K]

theorem exists_projective_bound {z : ℚ} (hz : 0 < z)
    (σ : K →+* ℂ) (w : K) (hw : σ w = (JSR.phi z : ℂ)) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ n : ℕ, ∃ t x y : K,
      IsIntegral ℤ t ∧ IsIntegral ℤ x ∧ IsIntegral ℤ y ∧
      house t ≤ S ^ (3 ^ n : ℕ) ∧ house x ≤ S ^ (3 ^ n : ℕ) ∧ house y ≤ S ^ (3 ^ n : ℕ) ∧
      σ x = σ t * (1 / (JSR.cubic^[n] z : ℂ)) ∧
      σ y = σ t * (1 / (JSR.cubic^[n] z : ℂ) * (JSR.phi z : ℂ) ^ (3 ^ n : ℕ)) ∧
      σ t ≠ 0 := by
  have halg : IsAlgebraic ℤ w := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
    (IsIntegral.of_finite ℚ w).isAlgebraic
  obtain ⟨h, hh, hw'⟩ := halg.exists_integral_multiple
  rw [zsmul_eq_mul] at hw'
  obtain ⟨R, hR, horb⟩ := exists_orbit_bound hz
  let H := max 1 (max (house (h : K)) (house ((h : K) * w)))
  have hH : 1 ≤ H := le_max_left _ _
  refine ⟨R * H, one_le_mul_of_one_le_of_one_le hR hH, ?_⟩
  intro n
  let N := (3 ^ n : ℕ)
  obtain ⟨a, b, ha, hb, he, ha', hb'⟩ := horb n
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have he' : (JSR.cubic^[n] z : ℂ) = (a : ℂ) / b := by
    rw [he]
    push_cast
    rfl
  have hbnd (c : ℤ) (hc : 0 < c) (hc' : 2 * (c : ℝ) ≤ R ^ N) (v : K)
      (hv : house v ≤ H) : house ((c : K) * v ^ N) ≤ (R * H) ^ N := by
    apply (house_mul_le _ _).trans
    rw [house_intCast, abs_of_pos hc, house_pow, mul_pow]
    have hcp : (0 : ℝ) < c := by positivity
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (house_nonneg v) hv N)
      (pow_nonneg (house_nonneg v) N) (by positivity)
  have hhH : house (h : K) ≤ H := le_trans (le_max_left _ _) (le_max_right _ _)
  have hwH : house ((h : K) * w) ≤ H := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨(a : K) * (h : K) ^ N, (b : K) * (h : K) ^ N, (b : K) * ((h : K) * w) ^ N,
    (isIntegral_intCast _).mul ((isIntegral_intCast _).pow _),
    (isIntegral_intCast _).mul ((isIntegral_intCast _).pow _),
    (isIntegral_intCast _).mul (hw'.pow _),
    hbnd a ha ha' _ hhH, hbnd b hb hb' _ hhH, hbnd b hb hb' _ hwH, ?_, ?_, ?_⟩
  · rw [he', map_mul, map_mul, map_pow, map_intCast, map_intCast, map_intCast]
    field_simp
  · simp only [he', map_mul, map_pow, map_intCast, hw, mul_pow, N]
    field_simp
  · rw [map_mul, map_pow, map_intCast, map_intCast]
    exact mul_ne_zero hac (pow_ne_zero N hhc)

theorem exists_beta_lower {z : ℚ} (hz : 0 < z)
    (σ : K →+* ℂ) (w : K) (hw : σ w = (JSR.phi z : ℂ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ, ∀ (D : ℕ) (a : Box D → ℤ) (n : ℕ),
      beta a z n ≠ 0 → 1 ≤ ‖beta a z n‖ * mass a ^ d * C ^ (3 ^ n * D) := by
  obtain ⟨S, hS, hb⟩ := exists_projective_bound hz σ w hw
  let d := Module.finrank ℚ K - 1
  refine ⟨S ^ (2 * (d + 1)), one_le_pow₀ hS, d, ?_⟩
  intro D a n ha
  obtain ⟨t, x, y, ht, hx, hy, ht', hx', hy', hu, hv, ht0⟩ := hb n
  have he : (S ^ (2 * (d + 1))) ^ (3 ^ n * D) =
      ((S ^ (3 ^ n : ℕ)) ^ (2 * D)) ^ (d + 1) := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    ring
  rw [he]
  exact aux_lower a σ ht hx hy ht' hx' hy' hu hv ht0 ha

end JSR.Boettcher
