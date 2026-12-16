import JSR.MultiJetFree

/-! # The inverse jets along positive cubic orbits -/

noncomputable section
open Filter Topology Asymptotics
namespace JSR.Multi

open Boettcher (G G_zero analytic_G)

theorem q_scale {x : ℝ} (hx : 0 < x) (n : ℕ) :
    q (1 / (cubic^[n] x : ℂ)) = (scale (Real.log (phi x)) n : ℂ) := by
  have h : 0 < cubic^[n] x := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact cubic_pos ih
  rw [q_reciprocal h, phi_cubic_iterate hx, scale, Real.exp_neg, Real.exp_log (phi_pos hx)]
  simp [one_div]

theorem iterate_jet {x : ℝ} (hx : 0 < x) :
    Jet (Real.log (phi x)) (fun n => 1 / (cubic^[n] x : ℂ)) coeff := by
  refine ⟨coeff_low, coeff_diag, fun e N => ?_⟩
  let u := fun n => 1 / (cubic^[n] x : ℂ)
  let l := Real.log (phi x)
  have hN (n : ℕ) : scale (l * (N : ℝ)) n = scale l n ^ N := by
    rw [scale, scale, ← neg_mul, mul_comm (-l), Real.exp_nat_mul,
      ← pow_mul, ← pow_mul, Nat.mul_comm]
  have hu : Tendsto u atTop (𝓝 0) :=
    (tendsto_nhdsWithin_iff.mp Boettcher.tendsto_reciprocal).1.comp
      (tendsto_cubic_iterate_of_pos hx)
  have hr := ((residual e N).an.continuousAt.tendsto.comp hu).norm
  have hb := hr.eventually (gt_mem_nhds
    (show ‖(residual e N).f 0‖ < ‖(residual e N).f 0‖ + 1 by linarith))
  apply IsBigO.of_bound (‖(residual e N).f 0‖ + 1)
  filter_upwards [hb, hu.eventually (analytic_G.continuousAt.eventually_ne
      (show G 0 ≠ 0 by simp [G_zero]))] with n hn hg
  have he := expansion e N (u n) hg
  rw [show q (u n) = (scale l n : ℂ) from q_scale hx n] at he
  change ‖u n ^ e - ∑ m ∈ Finset.range N, (coeff e m : ℂ) * (scale l n : ℂ) ^ m‖ ≤
    _ * ‖scale (l * N) n‖
  rw [he, hN, norm_mul, norm_pow, Complex.norm_real, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt hn) (by positivity)

theorem orbit_jet (a : ℕ) (ha : 0 < a) :
    ∃ c : ℕ → ℕ → ℚ, Jet (Real.log (phi (196418 * (a : ℝ))))
      (fun n => (1 : ℂ) / (196418 * (Relations.T^[n] a : ℂ))) c ∧ Free c := by
  refine ⟨coeff, ?_, free_coeff⟩
  have h := iterate_jet (show 0 < 196418 * (a : ℝ) by positivity)
  simpa only [← Relations.scaled_iterate, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast] using h

end JSR.Multi
