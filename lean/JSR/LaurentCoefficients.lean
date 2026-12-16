import JSR.LaurentJets

/-!
# Nonvanishing of all Taylor coefficients for exponents prime to three

For `W a t = exp (a K(t))`, Leibniz's rule applied to `W' = a W K'`
gives `3 ^ n W⁽ⁿ⁾(0) ≡ a ^ n` modulo three in the integers.
-/

noncomputable section
open Filter Topology
namespace JSR.Boettcher

def W (a : ℕ) (t : ℂ) := Complex.exp (a * K t)

@[simp] theorem W_zero (a : ℕ) : W a 0 = 1 := by simp [W]

theorem analyticAt_W (a : ℕ) : AnalyticAt ℂ (W a) 0 :=
  ((analyticAt_const (v := (a : ℂ))).fun_mul analyticAt_K_zero).cexp

private theorem deriv_W (a : ℕ) :
    deriv (W a) =ᶠ[𝓝 0] fun z => (a : ℂ) * (W a z * deriv K z) := by
  filter_upwards [analyticAt_K_zero.eventually_analyticAt] with z hz
  unfold W
  rw [(hz.differentiableAt.hasDerivAt.const_mul (a : ℂ)).cexp.deriv]
  ring

private theorem deriv_W_step (a n : ℕ) :
    (3 : ℂ) ^ (n+1) * iteratedDeriv (n+1) (W a) 0 =
    (a : ℂ) * ((∑ i ∈ Finset.range n,
      (n.choose i : ℂ) * (3 ^ i * iteratedDeriv i (W a) 0) *
        (3 ^ (n-i+1) * iteratedDeriv (n-i+1) K 0)) +
      3 ^ n * iteratedDeriv n (W a) 0) := by
  rw [iteratedDeriv_succ', (deriv_W a).iteratedDeriv_eq n,
    iteratedDeriv_const_mul_field _ (fun z => W a z * deriv K z),
    iteratedDeriv_fun_mul (analyticAt_W a).contDiffAt analyticAt_K_zero.deriv.contDiffAt,
    mul_left_comm, Finset.sum_range_succ, mul_add, Finset.mul_sum]
  congr 2
  · apply Finset.sum_congr rfl
    intro i hi
    rw [← iteratedDeriv_succ', show n + 1 = i + (n-i+1) by have := Finset.mem_range.mp hi; omega,
      pow_add]
    ring
  · rw [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero, pow_succ]
    linear_combination (3 : ℂ)^n * iteratedDeriv n (W a) 0 * three_mul_deriv_K

theorem scaled_deriv_W (a n : ℕ) :
    ∃ b : ℤ, (3 : ℂ) ^ n * iteratedDeriv n (W a) 0 = (a : ℂ) ^ n + 3 * b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨0, by simp⟩
    | succ n =>
      obtain ⟨b, hb⟩ := ih n (by omega)
      have hsum : ∃ c : ℤ, (∑ i ∈ Finset.range n,
          (n.choose i : ℂ) * (3 ^ i * iteratedDeriv i (W a) 0) *
            (3 ^ (n-i+1) * iteratedDeriv (n-i+1) K 0)) = 3 * c := by
        have hterm : ∀ i < n, ∃ v : ℤ,
            (n.choose i : ℂ) * (3 ^ i * iteratedDeriv i (W a) 0) *
              (3 ^ (n-i+1) * iteratedDeriv (n-i+1) K 0) = 3 * v := by
          intro i hi
          obtain ⟨u, hu⟩ := ih i (by omega)
          obtain ⟨v, hv⟩ := scaled_deriv_K (by omega : 2 ≤ n-i+1)
          refine ⟨(n.choose i : ℤ) * ((a : ℤ) ^ i + 3 * u) * v, ?_⟩
          rw [hu, hv]
          push_cast
          ring
        choose! v hv using hterm
        refine ⟨∑ i ∈ Finset.range n, v i, ?_⟩
        rw [Int.cast_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => hv i (Finset.mem_range.mp hi)
      obtain ⟨c, hc⟩ := hsum
      refine ⟨(a : ℤ) * (b + c), ?_⟩
      rw [deriv_W_step, hc, hb, pow_succ]
      push_cast
      ring

theorem taylor_W (a : ℕ) (ha : ¬ 3 ∣ a) (n : ℕ) :
    ∃ q : ℚ, q ≠ 0 ∧ (q : ℂ) = iteratedDeriv n (W a) 0 / n.factorial := by
  obtain ⟨b, hb⟩ := scaled_deriv_W a n
  have hn : (a : ℤ) ^ n + 3 * b ≠ 0 := by
    intro h
    apply ha
    apply Nat.prime_three.dvd_of_dvd_pow (n := n)
    rw [← Int.natCast_dvd_natCast, Nat.cast_pow]
    exact ⟨-b, by norm_num; linarith⟩
  have hq : (a : ℚ) ^ n + 3 * b ≠ 0 := by exact_mod_cast hn
  have hp := Nat.factorial_pos n
  refine ⟨((a : ℚ) ^ n + 3 * b) / (3 ^ n * n.factorial), div_ne_zero hq (by positivity), ?_⟩
  push_cast
  rw [← hb]
  field_simp

theorem deriv_W_two : deriv (W 2) 0 = 2 / 3 := by
  rw [(deriv_W 2).eq_of_nhds, W_zero]
  push_cast
  linear_combination (2/3 : ℂ) * three_mul_deriv_K

end JSR.Boettcher
