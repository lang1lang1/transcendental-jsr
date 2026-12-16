import JSR.Coordinate
import JSR.Ratios
import Mathlib.Algebra.Ring.Periodic

/-!
# Decimation at a periodic word

At a free letter of the expanded sequence, multiply its limiting quotient
by the next two quotients at spacing `j`. After division by `1 + t`, the
product solves the quotient recursion on the original sequence at `tau t`.
Uniqueness therefore gives a local identity, even without periodicity.
-/

noncomputable section

namespace JSR.Path

open Finset Function

def E (s : Bool) (y : ℤ → Bool) (i : ℤ) : Bool :=
  if i % 3 = 0 then s else if i % 3 = 1 then !s else y (i / 3)

variable (s : Bool) (y : ℤ → Bool) (i : ℤ)

@[simp] theorem E_zero : E s y (3 * i) = s := by
  simp [E]

@[simp] theorem E_one : E s y (3 * i + 1) = !s := by
  simp [E]

@[simp] theorem E_two : E s y (3 * i + 2) = y i := by
  have h : (3 * i + 2) / 3 = i := by omega
  simp [E, h]

variable {y} {j : ℤ} {p : ℕ} {t : ℝ}

theorem periodic_E (hy : Periodic y (p : ℤ)) : Periodic (E s y) ((3 * p : ℕ) : ℤ) := by
  intro a
  have hm : (a + ((3 * p : ℕ) : ℤ)) % 3 = a % 3 := by push_cast; omega
  have hd : (a + ((3 * p : ℕ) : ℤ)) / 3 = a / 3 + p := by push_cast; omega
  simp only [E, hm, hd, hy _]

theorem periodic_xi (hy : Periodic y (p : ℤ)) (t : ℝ) (j : ℤ) :
    Periodic (xi t y j) (p : ℤ) := by
  have h (n : ℕ) : Periodic (history y j n) (p : ℤ) := by
    induction n with
    | zero => intro a; simp [history, hy _]
    | succ n ih => intro a; simp only [history, hy a, ih.sub_const j a]
  intro a
  unfold xi
  congr 1
  funext n
  simp only [approxRatio, h n a]

def g (t : ℝ) (x : ℤ → Bool) (j i : ℤ) := Real.log (xi t x j i)

def L (t : ℝ) (x : ℤ → Bool) (i : ℤ) :=
  2 * (K t - g t x 1 i) + (K t - g t x 2 i) +
    (5 * (K (tau t) - g (tau t) x 1 i) + 2 * (K (tau t) - g (tau t) x 5 i) +
      (K (tau t) - g (tau t) x 7 i))

def D (t : ℝ) (x : ℤ → Bool) (p : ℕ) := ∑ i ∈ range p, L t x i

theorem periodic_g (hy : Periodic y (p : ℤ)) (t : ℝ) (j : ℤ) :
    Periodic (g t y j) (p : ℤ) := (periodic_xi hy t j).comp Real.log

theorem periodic_L (hy : Periodic y (p : ℤ)) (t : ℝ) :
    Periodic (L t y) (p : ℤ) := by
  intro a
  simp only [L, periodic_g hy _ _ a]

private theorem triple_recursion {a b c A B C u v : ℝ}
    (ht : 0 ≤ t) (ha : 0 < a) (hb : 0 < b)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (ea : a = 1 + t * u / C) (eb : b = 1 - t * u / a) (ec : c = 1 + t / b)
    (eB : B = 1 - t * v / A) (eC : C = 1 + t / B) :
    a * b * c / (1 + t) = 1 - tau t * (u * v) / (A * B * C / (1 + t)) := by
  have h₁ : a * b * c = (1 + t) * a - t * u := by
    rw [ec, mul_add, mul_one, mul_assoc a b, mul_div_cancel₀ _ hb.ne', eb]
    field_simp
    ring
  have h₂ : (1 + t - C) * (A * B) = -(t ^ 2 * v) := by
    rw [eC, show 1 + t - (1 + t / B) = t - t / B by ring]
    rw [sub_mul, show t / B * (A * B) = t * A by field_simp, eB]
    field_simp
    ring
  rw [h₁, ea, tau]
  field_simp
  linear_combination t * u * h₂

private def triple (t : ℝ) (x : ℤ → Bool) (j i : ℤ) : ℝ :=
  xi t x j (3 * i + 2) * xi t x j (3 * i + 2 + j) * xi t x j (3 * i + 2 + 2 * j) /
    (1 + t)

private theorem triple_eq (ht : 0 ≤ t) (ht' : t ≤ 1 / 5) (hj : j % 3 ≠ 0) :
    triple t (E s y) j i = 1 - tau t * sign ℝ (y i) * sign ℝ (y (i - j)) /
      triple t (E s y) j (i - j) := by
  have ht₀ := (abs_of_nonneg ht).trans_le ht'
  let r := if j % 3 = 1 then s else !s
  have h₁ (k : ℤ) : E s y (3 * k + 2 + j) = r := by
    unfold E r
    split_ifs <;> first | rfl | omega
  have h₂ (k : ℤ) : E s y (3 * k + 2 + 2 * j) = !r := by
    unfold E r
    split_ifs <;> first | rfl | exact (Bool.not_not _).symm | omega
  have eb (k : ℤ) : xi t (E s y) j (3 * k + 2 + j) =
      1 - t * (sign ℝ (y k) * sign ℝ r) / xi t (E s y) j (3 * k + 2) := by
    rw [xi_eq _ _ _ ht₀, h₁, add_sub_cancel_right, E_two, mul_assoc, mul_comm (sign ℝ r)]
  have ec (k : ℤ) : xi t (E s y) j (3 * k + 2 + 2 * j) =
      1 + t / xi t (E s y) j (3 * k + 2 + j) := by
    rw [xi_eq _ _ _ ht₀, h₂, show 3 * k + 2 + 2 * j - j = 3 * k + 2 + j by ring,
      h₁, sign_not, mul_assoc, neg_mul, sign_mul_self]
    simp [neg_div]
  have ea : xi t (E s y) j (3 * i + 2) =
      1 + t * (sign ℝ (y i) * sign ℝ r) / xi t (E s y) j (3 * (i - j) + 2 + 2 * j) := by
    rw [xi_eq _ _ _ ht₀, E_two, show 3 * i + 2 - j = 3 * (i - j) + 2 + 2 * j by ring,
      h₂, sign_not, mul_assoc]
    simp [neg_div]
  have h := triple_recursion ht (xi_pos _ _ _ ht₀) (xi_pos _ _ _ ht₀)
    (xi_pos _ _ _ ht₀) (xi_pos _ _ _ ht₀) (xi_pos _ _ _ ht₀) ea (eb i) (ec i)
    (eb (i - j)) (ec (i - j))
  rw [mul_mul_mul_comm (sign ℝ (y i)), sign_mul_self, mul_one, ← mul_assoc] at h
  exact h

private theorem tau_bound (ht : 0 ≤ t) (ht' : t ≤ 1 / 5) : tau t ≤ 1 / 125 := by
  rw [tau, div_le_iff₀ (by positivity)]
  nlinarith [pow_le_pow_left₀ ht ht' 3]

theorem triple_product (ht : 0 ≤ t) (ht' : t ≤ 1 / 5) (hj : j % 3 ≠ 0) :
    xi t (E s y) j (3 * i + 2) * xi t (E s y) j (3 * i + 2 + j) *
      xi t (E s y) j (3 * i + 2 + 2 * j) = (1 + t) * xi (tau t) y j i := by
  have ht₀ := (abs_of_nonneg ht).trans_le ht'
  have ht₁ := (abs_of_nonneg (tau_nonneg ht)).trans_le ((tau_le_self ht).trans ht')
  rw [mul_comm (1 + t), ← div_eq_iff (by positivity : 1 + t ≠ 0)]
  change triple t (E s y) j i = _
  refine xi_unique y j i ht₁ ?_ (fun k => triple_eq s k ht ht' hj)
  intro k
  have hl : 1 / 5 ≤ triple t (E s y) j (k - j) := by
    unfold triple
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (b := (2 / 3 : ℝ) * (2 / 3) * (2 / 3)) (by linarith) ?_
    exact mul_le_mul (mul_le_mul (xi_bounds _ _ _ ht₀).1 (xi_bounds _ _ _ ht₀).1
      (by norm_num) (xi_pos _ _ _ ht₀).le) (xi_bounds _ _ _ ht₀).1
      (by norm_num) (mul_pos (xi_pos _ _ _ ht₀) (xi_pos _ _ _ ht₀)).le
  have h₀ : 0 ≤ tau t / triple t (E s y) j (k - j) :=
    div_nonneg (tau_nonneg ht) (by linarith)
  have h₁ : tau t / triple t (E s y) j (k - j) ≤ 1 / 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith [tau_bound ht ht']
  rw [triple_eq s k ht ht' hj]
  cases y k <;> cases y (k - j) <;> simp [neg_div] <;> constructor <;> linarith

theorem g_triple (ht : 0 ≤ t) (ht' : t ≤ 1 / 5) (hj : j % 3 ≠ 0) :
    g t (E s y) j (3 * i + 2) + g t (E s y) j (3 * i + 2 + j) +
      g t (E s y) j (3 * i + 2 + 2 * j) = Real.log (1 + t) + g (tau t) y j i := by
  have ht₀ := (abs_of_nonneg ht).trans_le ht'
  have ht₁ := (abs_of_nonneg (tau_nonneg ht)).trans_le ((tau_le_self ht).trans ht')
  unfold g
  rw [← Real.log_mul (xi_pos _ _ _ ht₀).ne' (xi_pos _ _ _ ht₀).ne',
    ← Real.log_mul (mul_pos (xi_pos _ _ _ ht₀) (xi_pos _ _ _ ht₀)).ne' (xi_pos _ _ _ ht₀).ne',
    triple_product s i ht ht' hj, Real.log_mul (by positivity) (xi_pos _ _ _ ht₁).ne']

private def row (p : ℕ) (f : ℤ → ℝ) (r : ℤ) := ∑ i ∈ range p, f (3 * i + r)

private theorem sum_rows (f : ℤ → ℝ) (p : ℕ) :
    ∑ i ∈ range (3 * p), f i = row p f 0 + row p f 1 + row p f 2 := by
  induction p with
  | zero => simp [row]
  | succ p ih =>
    rw [mul_add, mul_one, sum_range_succ, sum_range_succ, sum_range_succ, ih]
    simp only [row, sum_range_succ, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat, add_zero]
    ring

private theorem row_periodic {f : ℤ → ℝ} (hf : Periodic f ((3 * p : ℕ) : ℤ)) :
    Periodic (row p f) 3 := by
  intro r
  have h := (sum_range_succ' (fun i : ℕ => f (3 * i + r)) p).symm.trans
    (sum_range_succ (fun i : ℕ => f (3 * i + r)) p)
  have hf' : f (3 * p + r) = f r := by
    rw [add_comm]
    simpa using hf r
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, hf', mul_zero, zero_add,
    add_left_inj, mul_add, mul_one] at h
  simpa only [row, add_assoc, add_comm (3 : ℤ) r] using h

theorem sum_triples {f : ℤ → ℝ} (hf : Periodic f ((3 * p : ℕ) : ℤ)) (hj : j % 3 ≠ 0) :
    ∑ i ∈ range (3 * p), f i = ∑ i ∈ range p, (f (3 * i + 2) + f (3 * i + 2 + j) +
      f (3 * i + 2 + 2 * j)) := by
  have h (r : ℤ) : row p f r = row p f (r % 3) := by
    rw [Int.emod_def, mul_comm (3 : ℤ)]
    simpa using ((row_periodic hf).int_mul (r / 3)).sub_eq r |>.symm
  rw [sum_rows, sum_add_distrib, sum_add_distrib]
  simp only [add_assoc]
  change row p f 0 + (row p f 1 + row p f 2) =
    row p f 2 + (row p f (2 + j) + row p f (2 + 2 * j))
  rw [h (2 + j), h (2 + 2 * j)]
  by_cases hj' : j % 3 = 1
  · rw [show (2 + j) % 3 = 0 by omega, show (2 + 2 * j) % 3 = 1 by omega]
    ring
  · rw [show (2 + j) % 3 = 1 by omega, show (2 + 2 * j) % 3 = 0 by omega]
    ring

theorem sum_deficit (hy : Periodic y (p : ℤ)) (ht : 0 ≤ t) (ht' : t ≤ 1 / 5) (hj : j % 3 ≠ 0) :
    ∑ i ∈ range (3 * p), (K t - g t (E s y) j i) =
      ∑ i ∈ range p, (K (tau t) - g (tau t) y j i) := by
  have h : Periodic (fun a => K t - g t (E s y) j a) ((3 * p : ℕ) : ℤ) := by
    intro a
    simp only [periodic_g (periodic_E s hy) t j a]
  rw [sum_triples h hj]
  apply sum_congr rfl
  intro k _
  linarith only [g_triple (y := y) s (k : ℤ) ht ht' hj, K_eq ht]

/-- Decimation of all five path families, including nonminimal periods. -/
theorem decimation (hy : Periodic y (p : ℤ)) (ht : 0 ≤ t) (ht' : t ≤ 1 / 5) :
    D t (E s y) (3 * p) = D (tau t) y p := by
  have h₁ (j : ℤ) := sum_deficit s (j := j) hy ht ht'
  have h₂ (j : ℤ) := sum_deficit s (j := j) hy (tau_nonneg ht) ((tau_le_self ht).trans ht')
  simp only [D, L, sum_add_distrib, ← mul_sum,
    h₁ (j := 1) (by decide), h₁ (j := 2) (by decide), h₂ (j := 1) (by decide),
    h₂ (j := 5) (by decide), h₂ (j := 7) (by decide)]

end JSR.Path
