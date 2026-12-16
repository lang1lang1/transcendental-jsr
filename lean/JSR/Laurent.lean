import JSR.LaurentCoefficients

/-!
# First negative Laurent coefficient at infinity

For the exponent `a`, the Taylor terms through `a / 2` of `W a` give the
polynomial part. After multiplication by the parity-dependent power of `x`,
the remaining terms have the form `σ + t R(t)` where `t = 1 / x ^ 2`
and `R` is analytic at zero.
-/

noncomputable section
open Polynomial Filter Topology
namespace JSR.Boettcher

private def polynomialPart (a : ℕ) (q : ℕ → ℚ) : ℚ[X] :=
  ∑ i ∈ Finset.range (a / 2 + 1), C (q i) * X ^ (a - 2*i)

private theorem polynomialPart_eval (a : ℕ) (q : ℕ → ℚ) {x : ℂ} (hx : x ≠ 0) :
    aeval x (polynomialPart a q) =
      x ^ a * ∑ i ∈ Finset.range (a / 2 + 1), (1 / x ^ 2) ^ i * (q i : ℂ) := by
  rw [polynomialPart, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [map_mul, aeval_C, map_pow, aeval_X, eq_ratCast, div_pow, one_pow, ← pow_mul]
  conv_rhs => lhs; rw [show a = (a-2*i) + 2*i by omega, pow_add]
  field_simp

private theorem taylor_sum (a : ℕ) (q : ℕ → ℚ)
    (hq : ∀ i, (q i : ℂ) = iteratedDeriv i (W a) 0 / i.factorial) (N : ℕ) :
    ∃ R, AnalyticAt ℂ R 0 ∧ ∀ t : ℂ,
      W a t = (∑ i ∈ Finset.range N, t ^ i * (q i : ℂ)) +
        t ^ N * ((q N : ℂ) + t * R t) := by
  obtain ⟨R, hR, he⟩ := (analyticAt_W a).exists_eq_sum_add_pow_mul (N+1)
  refine ⟨R, hR, fun t => ?_⟩
  rw [he, Finset.sum_range_succ, add_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [hq, smul_eq_mul]
    ring
  · rw [hq, smul_eq_mul, smul_eq_mul, pow_succ]
    ring

private theorem laurent_remainder (a : ℕ) (q : ℕ → ℚ)
    (hq : ∀ i, (q i : ℂ) = iteratedDeriv i (W a) 0 / i.factorial) :
    ∃ R, AnalyticAt ℂ R 0 ∧ ∀ x : ℂ, x ≠ 0 →
      (phi x ^ a - aeval x (polynomialPart a q)) * x ^ (if Even a then 2 else 1 : ℕ) =
      (q (a/2+1) : ℂ) + (1 / x ^ 2) * R (1 / x ^ 2) := by
  obtain ⟨R, hR, he⟩ := taylor_sum a q hq (a/2+1)
  refine ⟨R, hR, fun x hx => ?_⟩
  have hp : a + (if Even a then 2 else 1 : ℕ) = 2 * (a/2+1) := by
    simp only [Nat.even_iff]
    split <;> omega
  have hphi : phi x ^ a = x ^ a * W a (1 / x ^ 2) := by
    rw [phi, mul_pow, W, Complex.exp_nat_mul]
  rw [hphi, he, mul_add, polynomialPart_eval a q hx, add_sub_cancel_left,
    ← mul_assoc, mul_right_comm, mul_right_comm (x ^ a), ← pow_add, hp, pow_mul,
    div_pow, one_pow]
  field_simp

theorem laurent (a : ℕ) (ha : ¬ 3 ∣ a) :
    ∃ Q : ℚ[X], ∃ σ : ℂ, σ ≠ 0 ∧ (a = 1 → Q = X) ∧
      (a = 2 → Q = X ^ 2 + C (2 / 3 : ℚ)) ∧
      Tendsto (fun x : ℝ => ((↑(JSR.phi x) : ℂ)^a - Polynomial.aeval (x : ℂ) Q) *
        (x : ℂ)^(if Even a then 2 else 1 : ℕ)) atTop (𝓝 σ) := by
  choose q hn hq using taylor_W a ha
  have h₀ : q 0 = 1 := by
    have h := hq 0
    apply Rat.cast_injective (α := ℂ)
    simpa using h
  refine ⟨polynomialPart a q, q (a/2+1), by exact_mod_cast hn _, ?_, ?_, ?_⟩
  · rintro rfl
    norm_num [polynomialPart, h₀]
  · rintro rfl
    have h₁ : q 1 = (2/3 : ℚ) := by
      have h := hq 1
      rw [iteratedDeriv_one, deriv_W_two] at h
      apply Rat.cast_injective (α := ℂ)
      simpa using h
    norm_num [polynomialPart, Finset.sum_range_succ, h₀, h₁]
  · obtain ⟨R, hR, he⟩ := laurent_remainder a q hq
    have ht : Tendsto (fun x : ℝ => 1 / (x : ℂ) ^ 2) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).inv_tendsto_atTop.ofReal
    have hR' := hR.continuousAt.tendsto.comp ht
    have h := (tendsto_const_nhds (x := (q (a/2+1) : ℂ))).add (ht.mul hR')
    rw [zero_mul, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← phi_ofReal, he x (by exact_mod_cast hx.ne')]
    rfl

end JSR.Boettcher
