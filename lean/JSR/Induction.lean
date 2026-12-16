import JSR.Runs
import JSR.Reduction

/-! Strong induction with a simultaneous parameter range. -/

open Finset Function
noncomputable section
namespace JSR.Path
open JSR.Gap

def PolyEstimate (t : ℝ) : Prop :=
  ∀ (x : Seq) (p : ℕ), 0 < p → Periodic x (p : ℤ) →
    delta x p * t^7 ≤ ∑ i ∈ range p, poly t x i ∧
    (Admissible x → ∑ i ∈ range p, poly t x i = 0)

theorem sum_rem (x : Seq) (p : ℕ) (t : ℝ) :
    ∑ i ∈ range p, rem t x i = D t x p - ∑ i ∈ range p, poly t x i := by
  simp only [D, rem, sum_sub_distrib]

theorem factor_bound {t : ℝ} (ht : t ≤ 1 / 2^35) :
    (13 : ℝ) / 16 ≤ 1 - 24 * 2^28 * t := by
  linarith

/-- Both positivity and the two constants in prop:path. -/
def PeriodBound (x : Seq) (p : ℕ) (t : ℝ) : Prop :=
  0 < D t x p ∧
  (13/16) * delta x p * t^7 ≤ delta x p * t^7 * (1 - 24 * 2^28 * t) ∧
  delta x p * t^7 * (1 - 24 * 2^28 * t) ≤ D t x p

theorem period_bound (hc : Closing)
    (hpoly : ∀ t, 0 < t → t ≤ 1 / 2^35 → PolyEstimate t)
    (htail : ∀ t, 0 < t → t ≤ 1 / 2^35 → TailEstimate t)
    (p : ℕ) (hp : 0 < p) (x : Seq) (hx : Periodic x (p : ℤ))
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1 / 2^35) : PeriodBound x p t := by
  induction p using Nat.strong_induction_on generalizing t x with
  | h p ih =>
    have good (y : Seq) (q : ℕ) (hq : 0 < q) (hqp : q < 3*p)
        (hy : Periodic y (q : ℤ)) (ha : Admissible y) : 0 < D t y q := by
      obtain ⟨z,k,hk,he,hz,hd⟩ := reduce_good hq hy ha ht.le (ht'.trans (by norm_num))
      rw [hd]
      exact (ih k (by omega) hk z hz _ (tau_pos ht) ((tau_le_self ht.le).trans ht')).1
    have hmid : (13/16) * delta x p * t^7 ≤ delta x p * t^7 * (1 - 24 * 2^28 * t) := by
      rw [mul_assoc, mul_comm (13/16 : ℝ)]
      exact mul_le_mul_of_nonneg_left (factor_bound ht') (mul_nonneg (delta_nonneg _ _) (by positivity))
    by_cases ha : Admissible x
    · have hpos := good x p hp (by omega) hx ha
      exact ⟨hpos, hmid, by simpa [(delta_zero_iff hp hx).mpr ha] using hpos.le⟩
    have htay := hpoly t ht ht'
    have hb := htail t ht ht'
    have hper (y : Seq) (q : ℕ) (hq : 0 < q) (hqp : q < 3*p)
        (hy : Periodic y (q : ℤ)) (ha : Admissible y) :
        0 ≤ ∑ i ∈ range q, rem t y i := by
      rw [sum_rem, (htay y q hq hy).2 ha, sub_zero]
      exact (good y q hq hqp hy ha).le
    have hrem := charge_runs hx (periodic_rem hx t) ha
      (fun i _ => (abs_le.mp (hb.1 x i)).1) (good_run_bound hc hb hper x)
    rw [sum_rem, tailBound] at hrem
    have hl : delta x p * t^7 * (1 - 24 * 2^28 * t) ≤ D t x p := by
      linarith only [hrem, (htay x p hp hx).1]
    have hd : 0 < delta x p := lt_of_le_of_ne (delta_nonneg _ _)
      (Ne.symm (mt (delta_zero_iff hp hx).mp ha))
    exact ⟨lt_of_lt_of_le (by positivity) (hmid.trans hl), hmid, hl⟩

theorem nonnegative_of_estimates (hc : Closing)
    (hpoly : ∀ t, 0 < t → t ≤ 1 / 2^35 → PolyEstimate t)
    (htail : ∀ t, 0 < t → t ≤ 1 / 2^35 → TailEstimate t) : DeficitNonnegative :=
  fun t ht ht' x p hp hx => (period_bound hc hpoly htail p hp x hx t ht ht').1.le

theorem infimum_of_estimates (hc : Closing)
    (hpoly : ∀ t, 0 < t → t ≤ 1 / 2^35 → PolyEstimate t)
    (htail : ∀ t, 0 < t → t ≤ 1 / 2^35 → TailEstimate t)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 2^35) : sInf (averages t) = 0 :=
  averages_inf_of_nonneg ht.le (ht'.trans (by norm_num))
    (nonnegative_of_estimates hc hpoly htail t ht ht')

end JSR.Path
