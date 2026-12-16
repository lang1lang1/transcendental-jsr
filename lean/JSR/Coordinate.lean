import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The real Böttcher coordinate

The parameter map on inverse squares turns the logarithm of the cubic
iteration into a telescoping sum. We work on the positive half-line.
-/

noncomputable section
open Filter Topology

namespace JSR

def cubic (z : ℝ) : ℝ := z ^ 3 + z

def tau (t : ℝ) : ℝ := t ^ 3 / (1 + t) ^ 2

variable {z t : ℝ}

theorem cubic_pos (hz : 0 < z) : 0 < cubic z := by
  unfold cubic
  positivity

theorem cubic_iterate_pos (hz : 0 < z) (n : ℕ) : 0 < cubic^[n] z := by
  induction n with
  | zero => exact hz
  | succ n ih => rw [Function.iterate_succ_apply']; exact cubic_pos ih

theorem tau_nonneg (ht : 0 ≤ t) : 0 ≤ tau t := by
  unfold tau
  positivity

theorem tau_pos (ht : 0 < t) : 0 < tau t := by
  unfold tau
  positivity

theorem tau_lt_self (ht : 0 < t) : tau t < t := by
  rw [tau, div_lt_iff₀ (by positivity)]
  nlinarith [sq_nonneg t]

theorem tau_le_self (ht : 0 ≤ t) : tau t ≤ t := by
  rcases ht.eq_or_lt with h | h
  · simp [← h, tau]
  · exact le_of_lt (tau_lt_self h)

theorem tau_iterate_bounds (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ tau^[n] t ∧ tau^[n] t ≤ t := by
  induction n with
  | zero => exact ⟨ht, le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨tau_nonneg ih.1, (tau_le_self ih.1).trans ih.2⟩

theorem tau_iterate_pos (ht : 0 < t) (n : ℕ) : 0 < tau^[n] t := by
  induction n with
  | zero => exact ht
  | succ n ih => rw [Function.iterate_succ_apply']; exact tau_pos ih

theorem tau_inv_sq (z : ℝ) : tau (1 / z ^ 2) = 1 / (cubic z) ^ 2 := by
  by_cases h : z = 0
  · simp [h, tau, cubic]
  rw [tau, cubic, show z ^ 3 + z = z * (1 + z ^ 2) by ring]
  field_simp
  ring

theorem tau_iterate_inv_sq (z : ℝ) (n : ℕ) :
    tau^[n] (1 / z ^ 2) = 1 / (cubic^[n] z) ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, tau_inv_sq]

def Kterm (t : ℝ) (n : ℕ) : ℝ :=
  (1 / 3 : ℝ) ^ n * (Real.log (1 + tau^[n] t) / 3)

/-- The logarithmic correction in the inverse square parameter. -/
def K (t : ℝ) : ℝ := ∑' n, Kterm t n

theorem Kterm_nonneg (ht : 0 ≤ t) (n : ℕ) : 0 ≤ Kterm t n := by
  have h := Real.log_nonneg (le_add_of_nonneg_right (a := 1) (tau_iterate_bounds ht n).1)
  unfold Kterm
  positivity

theorem Kterm_le (ht : 0 ≤ t) (n : ℕ) :
    Kterm t n ≤ (1 / 3 : ℝ) ^ n * (Real.log (1 + t) / 3) := by
  obtain ⟨h, h'⟩ := tau_iterate_bounds ht n
  unfold Kterm
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) (by norm_num))
    (by positivity)

theorem Kterm_majorant (t : ℝ) :
    HasSum (fun n : ℕ => (1 / 3 : ℝ) ^ n * (Real.log (1 + t) / 3))
      (Real.log (1 + t) / 2) := by
  convert (hasSum_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_right
    (Real.log (1 + t) / 3) using 1
  ring

theorem hasSum_K (ht : 0 ≤ t) : HasSum (Kterm t) (K t) :=
  (Summable.of_nonneg_of_le (Kterm_nonneg ht) (Kterm_le ht)
    (Kterm_majorant t).summable).hasSum

theorem K_nonneg (ht : 0 ≤ t) : 0 ≤ K t :=
  tsum_nonneg (Kterm_nonneg ht)

theorem K_le (ht : 0 ≤ t) : K t ≤ Real.log (1 + t) / 2 :=
  hasSum_le (Kterm_le ht) (hasSum_K ht) (Kterm_majorant t)

theorem K_lt (ht : 0 < t) : K t < Real.log (1 + t) / 2 := by
  rw [← (Kterm_majorant t).tsum_eq]
  apply (hasSum_K ht.le).summable.tsum_lt_tsum (i := 1)
    (Kterm_le ht.le) _ (Kterm_majorant t).summable
  unfold Kterm
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  have h := tau_pos ht
  rw [Function.iterate_one]
  exact div_lt_div_of_pos_right (Real.log_lt_log (by positivity)
    (add_lt_add_right (tau_lt_self ht) 1)) (by norm_num)

theorem K_eq (ht : 0 ≤ t) : 3 * K t = Real.log (1 + t) + K (tau t) := by
  have h : (fun n => Kterm t (n + 1)) = fun n => (1 / 3 : ℝ) * Kterm (tau t) n := by
    funext n
    rw [Kterm, Kterm, Function.iterate_succ_apply, pow_succ]
    ring
  rw [K, (hasSum_K ht).summable.tsum_eq_zero_add, h, tsum_mul_left, K]
  simp only [Kterm, pow_zero, Function.iterate_zero_apply]
  ring

theorem K_pos (ht : 0 < t) : 0 < K t := by
  have h := Real.log_pos (show 1 < 1 + t by linarith)
  linarith [K_eq ht.le, K_nonneg (tau_nonneg ht.le)]

theorem log_cubic (hz : 0 < z) :
    Real.log (cubic z) = 3 * Real.log z + Real.log (1 + 1 / z ^ 2) := by
  have h : cubic z = z ^ 3 * (1 + 1 / z ^ 2) := by
    unfold cubic
    field_simp
  rw [h, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  norm_num

theorem log_cubic_iterate (hz : 0 < z) (n : ℕ) :
    Real.log (cubic^[n] z) * (1 / (3 : ℝ) ^ n) =
      Real.log z + ∑ i ∈ Finset.range n, Kterm (1 / z ^ 2) i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', log_cubic (cubic_iterate_pos hz n),
      Finset.sum_range_succ, ← add_assoc, ← ih, Kterm, tau_iterate_inv_sq, pow_succ, div_pow]
    field_simp
    ring

/-- The normalized real Böttcher coordinate, identified with the root
limit in `tendsto_cubic_roots`. -/
def phi (z : ℝ) : ℝ := z * Real.exp (K (1 / z ^ 2))

theorem phi_pos (hz : 0 < z) : 0 < phi z :=
  mul_pos hz (Real.exp_pos _)

theorem lt_phi (hz : 0 < z) : z < phi z := by
  exact lt_mul_of_one_lt_right hz (Real.one_lt_exp_iff.mpr (K_pos (by positivity)))

theorem log_phi_div (hz : 0 < z) : Real.log (phi z / z) = K (1 / z ^ 2) := by
  rw [phi, mul_div_cancel_left₀ _ hz.ne', Real.log_exp]

theorem log_phi (hz : 0 < z) : Real.log (phi z) = Real.log z + K (1 / z ^ 2) := by
  rw [phi, Real.log_mul hz.ne' (Real.exp_pos _).ne', Real.log_exp]

theorem tendsto_cubic_roots (hz : 0 < z) :
    Tendsto (fun n : ℕ => (cubic^[n] z) ^ (1 / (3 : ℝ) ^ n)) atTop (𝓝 (phi z)) := by
  have h := (hasSum_K (show 0 ≤ 1 / z ^ 2 by positivity)).tendsto_sum_nat
  have he := (h.const_add (Real.log z)).rexp
  rw [Real.exp_add, Real.exp_log hz] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [Real.rpow_def_of_pos (cubic_iterate_pos hz n), log_cubic_iterate hz]

theorem phi_cubic (hz : 0 < z) : phi (cubic z) = phi z ^ 3 := by
  apply Real.log_injOn_pos (phi_pos (cubic_pos hz)) (pow_pos (phi_pos hz) 3)
  rw [log_phi (cubic_pos hz), Real.log_pow, log_phi hz, log_cubic hz, ← tau_inv_sq]
  push_cast
  linarith [K_eq (show 0 ≤ 1 / z ^ 2 by positivity)]

theorem phi_cubic_iterate (hz : 0 < z) (n : ℕ) :
    phi (cubic^[n] z) = phi z ^ (3 ^ n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', phi_cubic (cubic_iterate_pos hz n), ih,
      pow_succ (3 : ℕ) n, pow_mul]

theorem phi_sq_lt (hz : 0 < z) : phi z ^ 2 < z ^ 2 + 1 := by
  apply (Real.log_lt_log_iff (pow_pos (phi_pos hz) 2) (by positivity)).mp
  have h : z ^ 2 + 1 = z ^ 2 * (1 + 1 / z ^ 2) := by field_simp
  rw [h, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, log_phi hz]
  push_cast
  linarith [K_lt (show 0 < 1 / z ^ 2 by positivity)]

theorem phi_sub_lt (hz : 0 < z) : phi z - z < 1 / (2 * z) := by
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [phi_sq_lt hz, sq_nonneg (phi z - z)]

theorem floor_phi {n : ℕ} (hn : 0 < n) : ⌊phi n⌋₊ = n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h' : (0 : ℝ) < n := by positivity
  refine (Nat.floor_eq_iff (phi_pos h').le).mpr ⟨(lt_phi h').le, ?_⟩
  have he : 1 / (2 * (n : ℝ)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith [phi_sub_lt h']

theorem tendsto_phi_div :
    Tendsto (fun z => phi z / z) atTop (𝓝 1) := by
  have h0 : Tendsto (fun z : ℝ => K (1 / z ^ 2)) atTop (𝓝 0) := by
    have hu : Tendsto (fun z : ℝ => 1 / z ^ 2 / 2) atTop (𝓝 0) := by
      simpa only [Pi.inv_apply, one_div, zero_div] using
        ((tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).inv_tendsto_atTop.div_const 2)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    · intro z
      exact K_nonneg (by positivity)
    · intro z
      have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / z ^ 2 by positivity)
      linarith [K_le (show 0 ≤ 1 / z ^ 2 by positivity)]
  have he := h0.rexp
  rw [Real.exp_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with z hz
  rw [phi, mul_div_cancel_left₀ _ hz.ne']

theorem tendsto_cubic_iterate (hz : 1 < z) : Tendsto (fun n => cubic^[n] z) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_pow_atTop_atTop_of_one_lt hz)
  refine Eventually.of_forall fun n => ?_
  dsimp only
  have h : 0 < z := by linarith
  induction n with
  | zero => exact hz.le
  | succ n ih =>
    have hp := cubic_iterate_pos h n
    rw [pow_succ, Function.iterate_succ_apply', cubic]
    by_cases hn : n = 0
    · subst n
      simp only [pow_zero, one_mul, Function.iterate_zero_apply]
      exact le_add_of_nonneg_left (by positivity)
    have h2 : z ≤ cubic^[n] z := (le_self_pow₀ hz.le hn).trans ih
    apply (mul_le_mul ih h2 h.le hp.le).trans
    nlinarith [mul_nonneg hp.le (sq_nonneg (cubic^[n] z - 1)), sq_nonneg (cubic^[n] z)]

end JSR
