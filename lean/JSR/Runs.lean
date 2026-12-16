import JSR.Windows

/-! Splitting a periodic sum into runs terminated by bad windows. -/

noncomputable section
open Function Finset
open scoped Classical
namespace JSR.Path

open JSR.Gap

def intervalSum (f : ℤ → ℝ) (a : ℤ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, f (a+k)

@[simp] theorem intervalSum_zero (f : ℤ → ℝ) (a : ℤ) : intervalSum f a 0 = 0 := by
  simp [intervalSum]

theorem intervalSum_add (f : ℤ → ℝ) (a : ℤ) (m n : ℕ) :
    intervalSum f a (m+n) = intervalSum f a m + intervalSum f (a+m) n := by
  simp [intervalSum, sum_range_add, add_assoc]

theorem intervalSum_succ (f : ℤ → ℝ) (a : ℤ) (n : ℕ) :
    intervalSum f a (n+1) = intervalSum f a n + f (a+n) := by
  simp [intervalSum, sum_range_succ]

theorem abs_intervalSum {f : ℤ → ℝ} {B : ℝ} (h : ∀ i, |f i| ≤ B) (a : ℤ) (n : ℕ) :
    |intervalSum f a n| ≤ n * B := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa using sum_le_sum (s := range n) (fun k _ => h (a + k))

def GoodRun (x : Seq) (a : ℤ) (n : ℕ) : Prop := ∀ k : ℕ, k < n → ¬ Bad x (a+k)

theorem GoodRun.cost_zero {x : Seq} {a : ℤ} {n : ℕ} (h : GoodRun x a n) :
    intervalSum (cost x) a n = 0 := by
  apply sum_eq_zero
  intro k hk
  simp [cost, h k (mem_range.mp hk)]

/-- If the last site is bad, every run can be paired with the next bad site. -/
theorem split_runs {x : Seq} {f : ℤ → ℝ} {p : ℕ} {B : ℝ}
    (hbad : ∀ i, Bad x i → -B ≤ f i)
    (hgood : ∀ l m, m < p → GoodRun x l m → -(23 * B) ≤ intervalSum f l m)
    (a : ℤ) (n : ℕ) (hn : n ≤ p) (hend : Bad x (a + n - 1)) :
    -(24 * B) * intervalSum (cost x) a n ≤ intervalSum f a n := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases hn0 : n = 0
    · simp [hn0]
    have hex : ∃ k : ℕ, k < n ∧ Bad x (a+k) :=
      ⟨n-1, by omega, by rwa [show a + ((n-1 : ℕ) : ℤ) = a + n - 1 by omega]⟩
    let m := Nat.find hex
    have hm : m < n ∧ Bad x (a+m) := Nat.find_spec hex
    have hg : GoodRun x a m := fun k hk hb =>
      Nat.find_min hex hk ⟨hk.trans hm.1, hb⟩
    have hc : cost x (a+m) = 1 := by simp [cost, hm.2]
    let r := n - (m+1)
    have hr : n = m + 1 + r := by omega
    have ih' := ih r (by omega) (a + ((m+1 : ℕ) : ℤ)) (by omega)
      (by rwa [show a + ((m+1 : ℕ) : ℤ) + (r : ℤ) - 1 = a + n - 1 by omega])
    rw [hr, intervalSum_add, intervalSum_add f, intervalSum_succ, intervalSum_succ f,
      hg.cost_zero, hc]
    linarith only [ih', hbad _ hm.2, hgood a m (hm.1.trans_le hn) hg]

theorem charge_runs {x : Seq} {f : ℤ → ℝ} {p : ℕ} {B : ℝ}
    (hx : Periodic x (p : ℤ)) (hf : Periodic f (p : ℤ)) (h : ¬ Admissible x)
    (hbad : ∀ i, Bad x i → -B ≤ f i)
    (hgood : ∀ l m, m < p → GoodRun x l m → -(23 * B) ≤ intervalSum f l m) :
    -(24 * B) * delta x p ≤ ∑ k ∈ range p, f k := by
  unfold Admissible at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hs := split_runs hbad hgood (i+1-p) p le_rfl
    (by rwa [show i + 1 - p + p - 1 = i by omega])
  rwa [intervalSum, intervalSum, sum_shift (periodic_cost hx), sum_shift hf] at hs

/-- The numerical content of closing an interval as in eq:close.
The preserved subinterval starts at a+u and has length m. -/
def Closing : Prop :=
  ∀ (x : Seq) (a : ℤ) (n : ℕ), 24 ≤ n → GoodRun x a n →
    ∃ (y : Seq) (q u m v : ℕ), 0 < q ∧ Periodic y (q : ℤ) ∧ Admissible y ∧
      n = u+m+v ∧ u+v ≤ 6 ∧ m ≤ q ∧ q ≤ m+14 ∧
      ∀ k : ℕ, k < m → x (a+u+k) = y (a+u+k)

def tailBound (t : ℝ) := 2 ^ 28 * t ^ 8

def TailEstimate (t : ℝ) : Prop :=
  (∀ x i, |rem t x i| ≤ tailBound t) ∧
  (∀ (x y : Seq) (a : ℤ) (n : ℕ), (∀ k : ℕ, k < n → x (a+k) = y (a+k)) →
    |intervalSum (rem t x) a n - intervalSum (rem t y) a n| ≤ tailBound t)

theorem tailBound_nonneg (t : ℝ) : 0 ≤ tailBound t := by
  unfold tailBound
  positivity

theorem good_run_bound {p : ℕ} {t : ℝ} (hc : Closing) (ht : TailEstimate t)
    (hperiod : ∀ (y : Seq) (q : ℕ), 0 < q → q < 3*p → Periodic y (q : ℤ) →
      Admissible y → 0 ≤ ∑ i ∈ range q, rem t y i)
    (x : Seq) (a : ℤ) (n : ℕ) (hn : n < p) (hg : GoodRun x a n) :
    -(23 * tailBound t) ≤ intervalSum (rem t x) a n := by
  have hb := tailBound_nonneg t
  by_cases hshort : n ≤ 23
  · apply le_trans _ (abs_le.mp (abs_intervalSum (ht.1 x) a n)).1
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by exact_mod_cast hshort) hb)
  obtain ⟨y,q,u,m,v,hq,hy,ha,he,huv,hm,hmq,hxy⟩ := hc x a n (by omega) hg
  have hp := hperiod y q hq (by omega) hy ha
  rw [← sum_shift (periodic_rem hy t) (a+u)] at hp
  change 0 ≤ intervalSum (rem t y) (a+u) q at hp
  rw [show q = m + (q-m) by omega, intervalSum_add] at hp
  have h₁ := (abs_le.mp (abs_intervalSum (ht.1 y) (a+u+m) (q-m))).2
  have h₂ := (abs_le.mp (ht.2 x y (a+u) m hxy)).1
  have h₃ := (abs_le.mp (abs_intervalSum (ht.1 x) a u)).1
  have h₄ := (abs_le.mp (abs_intervalSum (ht.1 x) (a+((u+m : ℕ) : ℤ)) v)).1
  have hnum : ((q-m : ℕ) : ℝ) + u + v + 1 ≤ 23 := by
    exact_mod_cast (show q-m+u+v+1 ≤ 23 by omega)
  rw [he, intervalSum_add, intervalSum_add]
  linarith only [hp,h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_right hnum hb]

end JSR.Path
