import JSR.FunctionTranscendence
import Mathlib.Analysis.Analytic.Order

/-!
# Rational Taylor approximations

Let `L = 3 ^ n`. The polynomial `H n` represents `u ^ L * f^[n] (1/u)`.
The functional equation gives `G ^ L = H n` modulo `u ^ L`. Since `G 0 = 1`,
one can extract the root to any precision up to `L` over the rationals.
-/

noncomputable section
open Polynomial Filter Topology
namespace JSR.Boettcher

def ev (p : ℚ[X]) (u : ℂ) : ℂ := p.eval₂ (Rat.castHom ℂ) u

theorem analyticAt_ev (p : ℚ[X]) : AnalyticAt ℂ (ev p) 0 := by
  have h := analyticAt_eval (analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))) (p.map (Rat.castHom ℂ))
  simp only [eval_map, id_eq] at h
  exact h

def H : ℕ → ℚ[X]
  | 0 => 1
  | n + 1 => H n ^ 3 + X ^ (2 * 3 ^ n) * H n

@[simp] theorem ev_H_zero (n : ℕ) : ev (H n) 0 = 1 := by
  unfold ev
  induction n with
  | zero => simp [H]
  | succ n ih =>
    rw [H, eval₂_add, eval₂_mul, eval₂_pow, eval₂_pow, eval₂_X, ih, zero_pow (by positivity)]
    ring

theorem ev_H (n : ℕ) {u : ℂ} (hu : u ≠ 0) :
    ev (H n) u = u ^ (3 ^ n : ℕ) * cubic^[n] (1 / u) := by
  unfold ev
  induction n with
  | zero => simp [H, hu]
  | succ n ih =>
    rw [H, eval₂_add, eval₂_mul, eval₂_pow, eval₂_pow, eval₂_X, ih, Function.iterate_succ_apply',
      pow_succ (3 : ℕ) n, Nat.mul_comm 2, pow_mul, pow_mul, cubic]
    ring

theorem phi_iterate {z : ℂ} (hz : 2 < ‖z‖) (n : ℕ) :
    2 < ‖cubic^[n] z‖ ∧ phi (cubic^[n] z) = phi z ^ (3 ^ n : ℕ) := by
  induction n with
  | zero => exact ⟨hz, by simp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', phi_cubic ih.1, ih.2, pow_succ (3 : ℕ) n, pow_mul]
    exact ⟨ih.1.trans (norm_cubic_gt ih.1), rfl⟩

theorem analytic_G : AnalyticAt ℂ G 0 := analyticAt_G (by norm_num)

theorem analytic_linear {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) :
    ∃ r, AnalyticAt ℂ r 0 ∧ ∀ u, f u = f 0 + u * r u := by
  obtain ⟨r, hr, h'⟩ := h.exists_eq_sum_add_pow_mul 1
  exact ⟨r, hr, by simpa [smul_eq_mul] using h'⟩

theorem G_pow_eq (n : ℕ) {u : ℂ} (hu : ‖u‖ < 1 / 2) :
    G u ^ (3 ^ n : ℕ) = ev (H n) u * G (u ^ (3 ^ n : ℕ) / ev (H n) u) := by
  by_cases h : u = 0
  · simp [h, zero_pow (show (3 ^ n : ℕ) ≠ 0 by positivity)]
  have ht : 2 < ‖1 / u‖ := by
    rw [norm_div, norm_one, lt_div_iff₀ (norm_pos_iff.mpr h)]
    linarith
  obtain ⟨hc, he⟩ := phi_iterate ht n
  have hn := ne_zero_of_norm_gt hc
  rw [ev_H n h, div_mul_eq_div_div, div_self (pow_ne_zero _ h),
    G_eq (one_div_ne_zero hn), one_div_one_div, he, G_eq h, mul_pow]
  field_simp

theorem G_pow_jet (n : ℕ) :
    ∃ r, AnalyticAt ℂ r 0 ∧ ∀ᶠ u in 𝓝 (0 : ℂ),
      G u ^ (3 ^ n : ℕ) - ev (H n) u = u ^ (3 ^ n : ℕ) * r u := by
  obtain ⟨r, hr, he⟩ := analytic_linear analytic_G
  let v : ℂ → ℂ := fun u => u ^ (3 ^ n : ℕ) / ev (H n) u
  have hv : AnalyticAt ℂ v 0 :=
    (analyticAt_id.fun_pow _).fun_div (analyticAt_ev _) (by simp)
  have hv0 : v 0 = 0 := by simp [v, zero_pow (show (3 ^ n : ℕ) ≠ 0 by positivity)]
  have hr' : AnalyticAt ℂ r (v 0) := hv0.symm ▸ hr
  refine ⟨_, hr'.fun_comp hv, ?_⟩
  have hl := (analyticAt_ev (H n)).continuousAt.eventually_ne
    (show ev (H n) 0 ≠ 0 by simp)
  filter_upwards [hl, Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)]
    with u hu hu'
  rw [G_pow_eq n (by simpa [Metric.mem_ball] using hu'), he, G_zero]
  unfold v
  field_simp
  ring

def dividedPower (a b : ℂ → ℂ) (n : ℕ) (u : ℂ) : ℂ :=
  ∑ i ∈ Finset.range n, a u ^ i * b u ^ (n - 1 - i)

theorem analyticAt_dividedPower {a b : ℂ → ℂ} (ha : AnalyticAt ℂ a 0)
    (hb : AnalyticAt ℂ b 0) (n : ℕ) : AnalyticAt ℂ (dividedPower a b n) 0 :=
  Finset.analyticAt_fun_sum _ fun _ _ => (ha.fun_pow _).fun_mul (hb.fun_pow _)

theorem dividedPower_mul (a b : ℂ → ℂ) (n : ℕ) (u : ℂ) :
    dividedPower a b n u * (a u - b u) = a u ^ n - b u ^ n :=
  geom_sum₂_mul (a u) (b u) n

/-- A correction by the inverse derivative of the power map at one
increases the order of contact by one. -/
theorem lift_jet {L k : ℕ} (hk : k + 1 ≤ L) {p q : ℚ[X]}
    (hp : ev p 0 = 1) {a b : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (he : ∀ᶠ u in 𝓝 (0 : ℂ), G u - ev p u = u ^ k * a u)
    (hf : ∀ᶠ u in 𝓝 (0 : ℂ), G u ^ L - ev q u = u ^ L * b u) :
    ∃ p' : ℚ[X], ev p' 0 = 1 ∧ ∃ r, AnalyticAt ℂ r 0 ∧
      ∀ᶠ u in 𝓝 (0 : ℂ), G u - ev p' u = u ^ (k + 1) * r u := by
  obtain ⟨c, hc, hce⟩ := analytic_linear
    (analyticAt_dividedPower analytic_G (analyticAt_ev p) L)
  have hd : dividedPower G (ev p) L 0 = L := by
    simp [dividedPower, G_zero, hp]
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have hq := hf.self_of_nhds
  rw [G_zero, one_pow, zero_pow (show L ≠ 0 by omega), zero_mul, sub_eq_zero] at hq
  have hev (u : ℂ) :
      ev (p + (q - p ^ L) * C (1 / (L : ℚ))) u =
        ev p u + (ev q u - ev p u ^ L) * (1 / (L : ℂ)) := by
    simp [ev, eval₂_add, eval₂_mul, eval₂_sub, eval₂_pow, eval₂_C]
  refine ⟨p + (q - p ^ L) * C (1 / (L : ℚ)), by rw [hev, hp, ← hq]; simp,
    fun u => (u ^ (L - (k + 1)) * b u - c u * a u) / L, ?_, ?_⟩
  · exact (((analyticAt_id.fun_pow _).fun_mul hb).fun_sub (hc.fun_mul ha)).fun_div
      analyticAt_const hL
  filter_upwards [he, hf] with u hu hu'
  have hdiff := dividedPower_mul G (ev p) L u
  rw [hce u, hd, hu] at hdiff
  have hpow : u ^ L = u ^ (k + 1) * u ^ (L - (k + 1)) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [hpow] at hu'
  rw [hev]
  field_simp
  linear_combination (L : ℂ) * hu + hdiff + hu'

/-- For each precision, the analytic germ of `G` agrees to that order with
a polynomial having rational coefficients. -/
theorem exists_rational_jet (N : ℕ) :
    ∃ p : ℚ[X], ev p 0 = 1 ∧ ∃ r, AnalyticAt ℂ r 0 ∧
      ∀ᶠ u in 𝓝 (0 : ℂ), G u - ev p u = u ^ N * r u := by
  induction N with
  | zero =>
    refine ⟨1, by simp [ev], fun u => G u - 1, analytic_G.fun_sub analyticAt_const, ?_⟩
    simp [ev]
  | succ k ih =>
    obtain ⟨p, hp, a, ha, he⟩ := ih
    obtain ⟨b, hb, hf⟩ := G_pow_jet k
    have hk : k + 1 ≤ 3 ^ k := (Nat.lt_two_pow_self).trans_le
      (Nat.pow_le_pow_left (by decide) k)
    exact lift_jet hk hp ha hb he hf

end JSR.Boettcher
