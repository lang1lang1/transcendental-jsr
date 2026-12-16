import JSR.ComplexCoordinate

/-!
# Positive inverse orbits at the parabolic fixed point

On inverse orbits tending to zero, the equation for the coordinate
contracts its distance from one by a factor of at least three per step.
Every fixed power of the argument contracts more slowly.
-/

noncomputable section
open Filter Topology

namespace JSR

variable {z : ℝ}

theorem tendsto_cubic_iterate_of_pos (hz : 0 < z) :
    Tendsto (fun n => cubic^[n] z) atTop atTop := by
  have he := tendsto_atTop_add_const_right atTop z
    (tendsto_natCast_atTop_atTop.const_mul_atTop (pow_pos hz 3))
  refine tendsto_atTop_mono' atTop (Eventually.of_forall fun n => ?_) he
  dsimp only
  induction n with
  | zero => simp
  | succ n ih =>
    have h : z ≤ cubic^[n] z := le_trans (le_add_of_nonneg_left (by positivity)) ih
    rw [Function.iterate_succ_apply', cubic]
    push_cast
    linarith [pow_le_pow_left₀ hz.le h 3]

theorem one_lt_phi (hz : 0 < z) : 1 < phi z := by
  obtain ⟨n, hn⟩ := ((tendsto_cubic_iterate_of_pos hz).eventually (eventually_gt_atTop 1)).exists
  have h := hn.trans (lt_phi (cubic_iterate_pos hz n))
  rw [phi_cubic_iterate hz] at h
  exact (one_lt_pow_iff_of_nonneg (phi_pos hz).le (by positivity)).mp h

theorem analyticAt_cubic_iterate (z : ℝ) (n : ℕ) : AnalyticAt ℝ (cubic^[n]) z := by
  induction n with
  | zero => exact analyticAt_id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact (ih.fun_pow 3).fun_add ih

/-- Real analytic continuation from infinity using the functional equation. -/
theorem analyticAt_phi (hz : 0 < z) : AnalyticAt ℝ phi z := by
  obtain ⟨n, hn⟩ := ((tendsto_cubic_iterate_of_pos hz).eventually (eventually_gt_atTop 2)).exists
  have h : AnalyticAt ℝ phi (cubic^[n] z) := by
    have hc : 2 < ‖(↑(cubic^[n] z) : ℂ)‖ := by
      rw [Complex.norm_of_nonneg (cubic_iterate_pos hz n).le]
      exact hn
    simpa only [Boettcher.phi_ofReal, Complex.ofReal_re] using
      (Boettcher.analyticAt_phi hc).re_ofReal
  have hlog := (h.comp (f := cubic^[n]) (analyticAt_cubic_iterate z n)).log
    (phi_pos (cubic_iterate_pos hz n))
  refine (hlog.fun_div (analyticAt_const (v := (3 : ℝ) ^ n)) (by positivity)).rexp.congr ?_
  filter_upwards [lt_mem_nhds hz] with x hx
  simp only [Function.comp_apply, phi_cubic_iterate hx, Real.log_pow]
  push_cast
  rw [mul_div_cancel_left₀ _ (by positivity), Real.exp_log (phi_pos hx)]

namespace InverseOrbit

theorem exists_preimage (hz : 0 < z) : ∃ y, 0 < y ∧ y ≤ z ∧ cubic y = z := by
  have h : Continuous cubic := (continuous_id.pow 3).add continuous_id
  have hz' : z ∈ Set.Icc (cubic 0) (cubic z) :=
    ⟨by simpa [cubic] using hz.le, le_add_of_nonneg_left (by positivity)⟩
  obtain ⟨y, ⟨hy, hyz⟩, he⟩ := intermediate_value_Icc hz.le h.continuousOn hz'
  refine ⟨y, hy.lt_of_ne ?_, hyz, he⟩
  intro h0
  rw [← h0] at he
  simp [cubic] at he
  exact hz.ne he

def preimage (x : Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) :=
  ⟨(exists_preimage x.property).choose, (exists_preimage x.property).choose_spec.1⟩

def point (n : ℕ) : ℝ := (preimage^[n] (⟨1, by simp⟩ : Set.Ioi (0 : ℝ))).val

theorem point_pos (n : ℕ) : 0 < point n :=
  (preimage^[n] (⟨1, by simp⟩ : Set.Ioi (0 : ℝ))).property

theorem point_succ (n : ℕ) : point (n + 1) ≤ point n ∧ cubic (point (n + 1)) = point n := by
  unfold point
  rw [Function.iterate_succ_apply']
  exact (exists_preimage (point_pos n)).choose_spec.2

theorem tendsto_point : Tendsto point atTop (𝓝 0) := by
  have ha : Antitone point := antitone_nat_of_succ_le fun n => (point_succ n).1
  have hb : BddBelow (Set.range point) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (point_pos n).le
  have h := tendsto_atTop_ciInf ha hb
  have hc : Continuous cubic := (continuous_id.pow 3).add continuous_id
  have he := (hc.tendsto _).comp ((tendsto_add_atTop_iff_nat 1).mpr h)
  have hfix : cubic (⨅ i, point i) = ⨅ i, point i := by
    refine tendsto_nhds_unique (he.congr' (Eventually.of_forall fun n => (point_succ n).2)) h
  rw [cubic, add_eq_right] at hfix
  rwa [← eq_zero_of_pow_eq_zero hfix]

def ratio (m n : ℕ) : ℝ := (phi (point n) - 1) / point n ^ m

theorem ratio_pos (m n : ℕ) : 0 < ratio m n :=
  div_pos (sub_pos.mpr (one_lt_phi (point_pos n))) (pow_pos (point_pos n) _)

theorem ratio_contracts (m : ℕ) :
    ∀ᶠ n in atTop, ratio m (n + 1) ≤ 1 / 2 * ratio m n := by
  have hlim : Tendsto (fun n => (1 + point (n + 1) ^ 2) ^ m) atTop (𝓝 1) := by
    simpa using ((((tendsto_add_atTop_iff_nat 1).mpr tendsto_point).pow 2).const_add 1).pow m
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2))]
    with n hn
  have hx := point_pos (n + 1)
  have hx' := point_pos n
  have hf := (point_succ n).2
  have hphi : 3 * (phi (point (n + 1)) - 1) ≤ phi (point n) - 1 := by
    rw [← hf, phi_cubic hx]
    nlinarith [mul_nonneg (sq_nonneg (phi (point (n + 1)) - 1))
      (show 0 ≤ phi (point (n + 1)) + 2 by linarith [one_lt_phi hx])]
  have hxpow : point n ^ m ≤ (3 / 2) * point (n + 1) ^ m := by
    have he : point n = (1 + point (n + 1) ^ 2) * point (n + 1) := by
      rw [← hf, cubic]
      ring
    rw [he, mul_pow]
    exact mul_le_mul_of_nonneg_right (le_of_lt hn) (by positivity)
  unfold ratio
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hp := sub_pos.mpr (one_lt_phi hx)
  linarith [mul_le_mul_of_nonneg_right hphi (pow_nonneg hx.le m),
    mul_le_mul_of_nonneg_left hxpow hp.le]

theorem tendsto_ratio (m : ℕ) : Tendsto (ratio m) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ratio_contracts m)
  rw [← tendsto_add_atTop_iff_nat N]
  have h : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * ratio m N) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).mul_const (ratio m N)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · exact fun n => (ratio_pos _ _).le
  · intro k
    dsimp only
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_add, pow_succ', mul_assoc]
      exact (hN (k + N) (Nat.le_add_left _ _)).trans
        (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem tendsto_phi : Tendsto (fun n => phi (point n)) atTop (𝓝 1) := by
  simpa [ratio] using (tendsto_ratio 0).add_const 1

end InverseOrbit
end JSR
