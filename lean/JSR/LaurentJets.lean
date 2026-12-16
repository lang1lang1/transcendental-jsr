import JSR.RationalJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Integral derivatives in the Böttcher expansion

Write `D = 3 d/dt`. At zero, `D K` equals one and every higher derivative
`D ^ n K` belongs to `3 ℤ`. This follows by iterating the logarithmic functional
equation up to the first term of order greater than `n`.
-/

noncomputable section
open Filter Topology
namespace JSR.Boettcher

private abbrev ZC : Subring ℂ := ⊥

private structure IntegralJet (f : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ f 0
  integral : ∀ n : ℕ, iteratedDeriv n f 0 ∈ ZC

namespace IntegralJet

variable {f g : ℂ → ℂ}

private theorem id : IntegralJet _root_.id := by
  refine ⟨analyticAt_id, fun n => ?_⟩
  rw [iteratedDeriv_id]
  split_ifs <;> first | exact ZC.zero_mem | exact ZC.one_mem

private theorem one : IntegralJet (fun _ => 1) := by
  refine ⟨analyticAt_const, fun n => ?_⟩
  rw [iteratedDeriv_const]
  split_ifs <;> first | exact ZC.zero_mem | exact ZC.one_mem

private theorem add (hf : IntegralJet f) (hg : IntegralJet g) :
    IntegralJet (fun z => f z + g z) := by
  refine ⟨hf.analytic.fun_add hg.analytic, fun n => ?_⟩
  rw [iteratedDeriv_fun_add hf.analytic.contDiffAt hg.analytic.contDiffAt]
  exact ZC.add_mem (hf.integral _) (hg.integral _)

private theorem mul (hf : IntegralJet f) (hg : IntegralJet g) :
    IntegralJet (fun z => f z * g z) := by
  refine ⟨hf.analytic.fun_mul hg.analytic, fun n => ?_⟩
  rw [iteratedDeriv_fun_mul hf.analytic.contDiffAt hg.analytic.contDiffAt]
  exact ZC.sum_mem fun i _ =>
    ZC.mul_mem (ZC.mul_mem (natCast_mem ZC _) (hf.integral _)) (hg.integral _)

private theorem pow (hf : IntegralJet f) (n : ℕ) :
    IntegralJet (fun z => f z ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private theorem inv (hf : IntegralJet f) (h₀ : f 0 = 1) :
    IntegralJet (fun z => (f z)⁻¹) := by
  have hn : f 0 ≠ 0 := h₀ ▸ one_ne_zero
  have ha := hf.analytic.fun_inv hn
  have he : (fun z => (f z)⁻¹ * f z) =ᶠ[𝓝 0] (fun _ => 1) := by
    filter_upwards [hf.analytic.continuousAt.eventually_ne hn] with z hz
    exact inv_mul_cancel₀ hz
  refine ⟨ha, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hm := he.iteratedDeriv_eq n
    rw [iteratedDeriv_fun_mul ha.contDiffAt hf.analytic.contDiffAt, Finset.sum_range_succ,
      Nat.sub_self, iteratedDeriv_zero, h₀, mul_one, Nat.choose_self, Nat.cast_one, one_mul] at hm
    rw [eq_sub_of_add_eq' hm]
    apply ZC.sub_mem (one.integral n)
    refine ZC.sum_mem fun i hi => ?_
    exact ZC.mul_mem (ZC.mul_mem (natCast_mem ZC _) (ih i (Finset.mem_range.mp hi))) (hf.integral _)

private theorem diff (hf : IntegralJet f) : IntegralJet (deriv f) := by
  refine ⟨hf.analytic.deriv, fun n => ?_⟩
  rw [← iteratedDeriv_succ']
  exact hf.integral _

private theorem log (hf : IntegralJet f) (h₀ : f 0 = 1) :
    IntegralJet (fun z => Complex.log (f z)) := by
  have hs : f 0 ∈ Complex.slitPlane := by simp [h₀]
  have he : deriv (fun z => Complex.log (f z)) =ᶠ[𝓝 0] fun z => deriv f z * (f z)⁻¹ := by
    filter_upwards [hf.analytic.eventually_analyticAt,
      hf.analytic.continuousAt.eventually (Complex.isOpen_slitPlane.eventually_mem hs)] with z hz hz'
    exact (hz.differentiableAt.hasDerivAt.clog hz').deriv.trans (div_eq_mul_inv _ _)
  refine ⟨hf.analytic.clog hs, fun n => ?_⟩
  cases n with
  | zero => simpa only [iteratedDeriv_zero, h₀, Complex.log_one] using ZC.zero_mem
  | succ n =>
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq n]
    exact (hf.diff.mul (hf.inv h₀)).integral _

end IntegralJet

@[simp] theorem tau_iterate_zero (j : ℕ) : tau^[j] 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih]; simp [tau]

private theorem integral_tau (j : ℕ) : IntegralJet (tau^[j]) := by
  induction j with
  | zero => exact IntegralJet.id
  | succ j ih =>
    rw [Function.iterate_succ']
    simp only [Function.comp_def, tau, div_eq_mul_inv]
    exact (ih.pow 3).mul (((IntegralJet.one.add ih).pow 2).inv (by simp))

private theorem integral_log_tau (j : ℕ) :
    IntegralJet (fun z => Complex.log (1 + tau^[j] z)) :=
  (IntegralJet.one.add (integral_tau j)).log (by simp)

private theorem tau_factor (j : ℕ) :
    ∃ g, AnalyticAt ℂ g 0 ∧ ∀ z, tau^[j] z = z ^ (3 ^ j : ℕ) * g z := by
  induction j with
  | zero => exact ⟨fun _ => 1, analyticAt_const, by simp⟩
  | succ j ih =>
    obtain ⟨g, hg, he⟩ := ih
    refine ⟨_, (hg.fun_pow 3).fun_div ((analyticAt_const (v := (1 : ℂ)) |>.fun_add
      (integral_tau j).analytic).fun_pow 2) (by simp), fun z => ?_⟩
    rw [Function.iterate_succ_apply', tau, pow_succ (3 : ℕ) j, pow_mul, ← mul_div_assoc,
      ← mul_pow, ← he]

theorem analyticAt_K_zero : AnalyticAt ℂ K 0 := analyticOnNhd_K 0 (by simp)

private theorem analytic_K_tau (j : ℕ) : AnalyticAt ℂ (fun z => K (tau^[j] z)) 0 := by
  have h : AnalyticAt ℂ K (tau^[j] 0) := by simpa using analyticAt_K_zero
  exact h.comp (integral_tau j).analytic

private theorem deriv_K_tau_zero {j n : ℕ} (h : n < 3 ^ j) :
    iteratedDeriv n (fun z => K (tau^[j] z)) 0 = 0 := by
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analytic_K_tau j)).mp _ n h
  apply (natCast_le_analyticOrderAt (analytic_K_tau j)).mpr
  obtain ⟨g, hg, he⟩ := tau_factor j
  obtain ⟨r, hr, hr'⟩ := analytic_linear analyticAt_K_zero
  have hr₀ : AnalyticAt ℂ r (tau^[j] 0) := by simpa using hr
  refine ⟨_, hg.fun_mul (hr₀.comp (integral_tau j).analytic), Eventually.of_forall fun z => ?_⟩
  rw [hr', K_zero, zero_add, sub_zero, smul_eq_mul, ← mul_assoc, ← he]
  rfl

private theorem deriv_K_tau (j n : ℕ) :
    3 * iteratedDeriv n (fun z => K (tau^[j] z)) 0 =
    iteratedDeriv n (fun z => Complex.log (1 + tau^[j] z)) 0 +
    iteratedDeriv n (fun z => K (tau^[j + 1] z)) 0 := by
  have he : (fun z => 3 * K (tau^[j] z)) =ᶠ[𝓝 (0 : ℂ)]
      fun z => Complex.log (1 + tau^[j] z) + K (tau^[j + 1] z) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with z hz
    have hl : ‖z‖ ≤ 1 / 2 := le_of_lt (by simpa [Metric.mem_ball] using hz)
    rw [Function.iterate_succ_apply', K_eq ((norm_tau_iterate_le hl j).trans hl)]
  have hd := he.iteratedDeriv_eq n
  rw [iteratedDeriv_const_mul_field 3 (fun z => K (tau^[j] z)),
    iteratedDeriv_fun_add (integral_log_tau j).analytic.contDiffAt
      (analytic_K_tau (j+1)).contDiffAt] at hd
  exact hd

theorem three_mul_deriv_K : 3 * deriv K 0 = 1 := by
  have h := deriv_K_tau 0 1
  rw [deriv_K_tau_zero (by decide : 1 < 3 ^ (0+1)), add_zero, iteratedDeriv_one,
    iteratedDeriv_one] at h
  have hd := ((hasDerivAt_id' (0 : ℂ)).const_add 1).clog (by simp)
  simpa using h.trans hd.deriv

private theorem integral_high_K {n : ℕ} (hn : 2 ≤ n) (m j : ℕ) (he : j + m + 1 = n) :
    (3 : ℂ) ^ m * iteratedDeriv n (fun z => K (tau^[j] z)) 0 ∈ ZC := by
  induction m generalizing j with
  | zero =>
    have hp : ∀ k : ℕ, k + 2 < 3 ^ (k + 1) := by
      intro k
      induction k with
      | zero => decide
      | succ k ih => rw [pow_succ (3 : ℕ) (k+1)]; omega
    have h : n < 3 ^ j := by
      have hh := hp (j-1)
      rw [show j-1+1 = j by omega] at hh
      omega
    rw [deriv_K_tau_zero h, mul_zero]
    exact ZC.zero_mem
  | succ m ih =>
    rw [pow_succ, mul_assoc, deriv_K_tau, mul_add]
    exact ZC.add_mem (ZC.mul_mem (ZC.pow_mem (by norm_num [Subring.mem_bot]) _)
      ((integral_log_tau j).integral n)) (ih (j+1) (by omega))

theorem scaled_deriv_K {n : ℕ} (hn : 2 ≤ n) :
    ∃ b : ℤ, (3 : ℂ) ^ n * iteratedDeriv n K 0 = 3 * b := by
  obtain ⟨b, hb⟩ := Subring.mem_bot.mp (integral_high_K hn (n-1) 0 (by omega))
  refine ⟨b, ?_⟩
  rw [hb, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rfl

end JSR.Boettcher
