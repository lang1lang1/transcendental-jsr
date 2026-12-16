import JSR.Induction
import JSR.MarkedClosing

/-! # Period induction using the first and last internal marks -/

open Function Finset JSR.Gap
namespace JSR.Path

/-- Charge at most 23 tails to each good run. For a long run its actual
marked subinterval gives the sharper bound of 21 tails. -/
theorem runs_from_marks {p : ℕ} {t : ℝ} (ht : TailEstimate t)
    (hperiod : ∀ (y : Seq) (q : ℕ), 0 < q → q < 2*p → Periodic y (q : ℤ) →
      Admissible y → 0 ≤ ∑ i ∈ range q, rem t y i)
    (x : Seq) (a : ℤ) (n : ℕ) (hn : n < p) (hg : GoodRun x a n) :
    -(23 * tailBound t) ≤ intervalSum (rem t x) a n := by
  have hb := tailBound_nonneg t
  by_cases hl : 24 ≤ n
  · refine le_trans ?_ (long_run_bound_from_marks ht hperiod hl hn hg)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by norm_num) hb)
  · refine le_trans ?_ (abs_le.mp (abs_intervalSum (ht.1 x) a n)).1
    exact neg_le_neg (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show n ≤ 23 by omega)) hb)

/-- Strong induction for the full parameter range. An admissible period
below twice the current period reduces to a strictly smaller one.
The admissible case gives strict positivity even with zero window cost. -/
theorem period_bound_from_marks
    (hpoly : ∀ t, 0 < t → t ≤ 1 / 2^35 → PolyEstimate t)
    (htail : ∀ t, 0 < t → t ≤ 1 / 2^35 → TailEstimate t)
    (p : ℕ) (hp : 0 < p) (x : Seq) (hx : Periodic x (p : ℤ))
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1 / 2^35) : PeriodBound x p t := by
  induction p using Nat.strong_induction_on generalizing t x with
  | h p ih =>
    have good (y : Seq) (q : ℕ) (hq : 0 < q) (hqp : q < 2*p)
        (hy : Periodic y (q : ℤ)) (ha : Admissible y) : 0 < D t y q := by
      obtain ⟨z,k,hk,he,hz,hd⟩ := reduce_good hq hy ha ht.le (ht'.trans (by norm_num))
      rw [hd]
      exact (ih k (by omega) hk z hz _ (tau_pos ht) ((tau_le_self ht.le).trans ht')).1
    have hmid : (13/16) * delta x p * t^7 ≤ delta x p * t^7 * (1 - 24 * 2^28 * t) := by
      rw [mul_assoc, mul_comm (13/16 : ℝ)]
      exact mul_le_mul_of_nonneg_left (factor_bound ht')
        (mul_nonneg (delta_nonneg _ _) (by positivity))
    by_cases ha : Admissible x
    · have hpos := good x p hp (by omega) hx ha
      exact ⟨hpos, hmid, by simpa [(delta_zero_iff hp hx).mpr ha] using hpos.le⟩
    have htay := hpoly t ht ht'
    have hb := htail t ht ht'
    have hper (y : Seq) (q : ℕ) (hq : 0 < q) (hqp : q < 2*p)
        (hy : Periodic y (q : ℤ)) (had : Admissible y) :
        0 ≤ ∑ i ∈ range q, rem t y i := by
      rw [sum_rem, (htay y q hq hy).2 had, sub_zero]
      exact (good y q hq hqp hy had).le
    have hrem := charge_runs hx (periodic_rem hx t) ha
      (fun i _ => (abs_le.mp (hb.1 x i)).1) (runs_from_marks hb hper x)
    rw [sum_rem, tailBound] at hrem
    have hl : delta x p * t^7 * (1 - 24 * 2^28 * t) ≤ D t x p := by
      linarith only [hrem, (htay x p hp hx).1]
    have hd : 0 < delta x p := lt_of_le_of_ne (delta_nonneg _ _)
      (Ne.symm (mt (delta_zero_iff hp hx).mp ha))
    exact ⟨lt_of_lt_of_le (by positivity) (hmid.trans hl), hmid, hl⟩

end JSR.Path
