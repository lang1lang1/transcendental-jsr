import JSR.Decimation

/-!
# Uniform boundary estimates

At the `k`th edge of a path the error in the logarithmic increment is at
most `2⁻ᵏ`. Summing along each residue class gives bounds independent of
the interval and the signs.
-/

noncomputable section
namespace JSR.Path

open Finset

variable {t z : ℝ} (x : ℤ → Bool) (j i : ℤ)

private theorem log_sub_le {a b : ℝ} (ha : 2 / 3 ≤ a) (hb : 2 / 3 ≤ b) :
    Real.log a - Real.log b ≤ 3 / 2 * |a - b| := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  rw [← Real.log_div ha'.ne' hb'.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos ha' hb')).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hb']
  nlinarith [le_abs_self (a - b), abs_nonneg (a - b)]

theorem log_approxRatio_error (ht : |t| ≤ 1 / 5) (n : ℕ) :
    |Real.log (approxRatio t x j i n) - g t x j i| ≤ (1 / 2) ^ n := by
  have h := dist_le_of_le_geometric_of_tendsto (1 / 2) (1 / 3) (by norm_num)
    (approxRatio_step x j i ht) (tendsto_approxRatio x j i ht) n
  rw [Real.dist_eq] at h
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  have ha : 2 / 3 ≤ approxRatio t x j i n := (ratio_bounds ht _).1
  have hb := (xi_bounds x j i ht).1
  have h' := log_sub_le hb ha
  rw [abs_sub_comm] at h'
  rw [g, abs_le]
  constructor <;> linarith [log_sub_le ha hb]

theorem abs_g_le (ht : |t| ≤ 1 / 5) : |g t x j i| ≤ 1 := by
  simpa using log_approxRatio_error x j i ht 0

/-- A finite word starting at `l` with `n` consecutive letters. -/
def segment (x : ℤ → Bool) (l : ℤ) (n : ℕ) : List Bool :=
  (List.range n).map fun k : ℕ => x (l + k)

@[simp] theorem segment_length (l : ℤ) (n : ℕ) : (segment x l n).length = n := by
  simp [segment]

theorem segment_succ (l : ℤ) (n : ℕ) :
    segment x l (n + 1) = segment x l n ++ [x (l + n)] := by
  simp [segment, List.range_succ]

/-- Subword of letters in residue class `r` at spacing `j`, starting the word at zero. -/
def lane (w : List Bool) (j r : ℕ) : List Bool :=
  (w.zipIdx.filter (fun p => p.2 % j == r)).map Prod.fst

@[simp] theorem lane_nil (j r : ℕ) : lane [] j r = [] := rfl

theorem lane_append (w : List Bool) (j r : ℕ) (b : Bool) :
    lane (w ++ [b]) j r =
      if w.length % j = r then lane w j r ++ [b] else lane w j r := by
  by_cases h : w.length % j = r <;> simp [lane, List.zipIdx_append, h]

theorem history_length (n : ℕ) : (history x j n i).length = n + 1 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [history, ih]

variable (l : ℤ) {d r : ℕ}

private theorem lane_before_aux (hr : r < d) (n k : ℕ)
    (hn : n ≤ k * d + r) (hm : k * d + r < n + d) :
    x (l + ↑(k * d + r)) :: (lane (segment x l n) d r).reverse =
      history x d k (l + ↑(k * d + r)) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rw [Nat.succ_mul] at hm; omega
  | succ n ih =>
    rw [segment_succ, lane_append, segment_length]
    by_cases he : n % d = r
    · rw [ite_eq_left he]
      have h : (n / d) * d + r = n := by rw [← he, Nat.div_add_mod']
      cases k with
      | zero => simp only [zero_mul, zero_add] at hn; omega
      | succ k =>
        have hkn : k = n / d := by
          rw [Nat.succ_mul] at hn hm
          rcases lt_trichotomy k (n / d) with hlt | heq | hgt
          · have hle := Nat.mul_le_mul_right d hlt
            rw [Nat.succ_mul] at hle
            omega
          · exact heq
          · have hle := Nat.mul_le_mul_right d hgt
            rw [Nat.succ_mul] at hle
            omega
        have h' : k * d + r = n := by rw [hkn, h]
        have e : l + ↑((k + 1) * d + r) - (d : ℤ) = l + n := by
          rw [Nat.succ_mul]
          omega
        have hprev := ih k h'.ge (by omega)
        rw [h'] at hprev
        rw [history, e, List.reverse_append, List.reverse_singleton,
          List.singleton_append, hprev]
    · have h : k * d + r ≠ n + d := by
        intro heq
        have hmod := congrArg (· % d) heq
        simp [Nat.mod_eq_of_lt hr, Nat.add_comm (k * d)] at hmod
        exact he hmod.symm
      rw [ite_eq_right he]
      exact ih k (by omega) (by omega)

theorem lane_before (hd : 0 < d) (n : ℕ) :
    x (l + n) :: (lane (segment x l n) d (n % d)).reverse =
      history x d (n / d) (l + n) := by
  have h := lane_before_aux x l (Nat.mod_lt n hd) n (n / d)
    (by rw [Nat.div_add_mod']) (by rw [Nat.div_add_mod']; omega)
  rwa [Nat.div_add_mod'] at h

private theorem log_C_append (hz : 0 < z) (ht : 1 / z ^ 2 ≤ 1 / 5)
    (w : List Bool) (b : Bool) :
    Real.log (C z (w ++ [b])) = Real.log (C z w) + Real.log z +
      Real.log (ratio (1 / z ^ 2) (b :: w.reverse)) := by
  have ht' : |1 / z ^ 2| ≤ 1 / 5 := (abs_of_pos (by positivity)).trans_le ht
  have h : C z (w ++ [b]) = C z w * z * ratio (1 / z ^ 2) (b :: w.reverse) := by
    rw [C_eq_mul_F hz.ne', C_eq_mul_F hz.ne', ← one_div, ratio_eq_div ht',
      List.length_append, List.length_singleton, pow_succ]
    have hF := F_ne_zero (t := (1 / z ^ 2)) ht' w
    field_simp
  have hp := C_pos hz ((one_div _).symm.trans_le ht) w
  rw [h, Real.log_mul (mul_pos hp hz).ne' (ratio_pos ht' _).ne', Real.log_mul hp.ne' hz.ne']

private theorem lane_boundary (hz : 0 < z) (ht : 1 / z ^ 2 ≤ 1 / 5) (hr : r < d) (n : ℕ) :
    |Real.log (C z (lane (segment x l n) d r)) -
      ∑ i ∈ range n, (if i % d = r then Real.log z + g (1 / z ^ 2) x d (l + i) else 0)| ≤
        2 * (1 - (1 / 2) ^ (lane (segment x l n) d r).length) := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    rw [segment_succ, lane_append, segment_length, sum_range_succ]
    by_cases he : n % d = r
    · rw [ite_eq_left he, ite_eq_left he, log_C_append hz ht, List.length_append,
        List.length_singleton, pow_succ (1 / 2 : ℝ)]
      subst r
      have h := lane_before x l (show 0 < d by omega) n
      rw [h]
      have hlen := congrArg List.length h
      simp only [List.length_cons, List.length_reverse, history_length, Nat.succ.injEq] at hlen
      have h₂ := log_approxRatio_error x d (l + n)
        ((abs_of_pos (by positivity)).trans_le ht) (n / d)
      rw [approxRatio] at h₂
      rw [hlen] at ih ⊢
      rw [abs_le] at ih h₂ ⊢
      constructor <;> linarith
    · simpa [he] using ih

def bundle (z : ℝ) (w : List Bool) (d : ℕ) := ∏ r ∈ range d, C z (lane w d r)

theorem bundle_pos (hz : 0 < z) (ht : 1 / z ^ 2 ≤ 1 / 5) (w : List Bool) (d : ℕ) :
    0 < bundle z w d :=
  prod_pos fun _ _ => C_pos hz ((one_div _).symm.trans_le ht) _

theorem boundary (hz : 0 < z) (ht : 1 / z ^ 2 ≤ 1 / 5) (hd : 0 < d) (n : ℕ) :
    |Real.log (bundle z (segment x l n) d) -
      ∑ i ∈ range n, (Real.log z + g (1 / z ^ 2) x d (l + i))| ≤ 2 * d := by
  let a (i : ℕ) := Real.log z + g (1 / z ^ 2) x d (l + i)
  have hs : ∑ i ∈ range n, a i = ∑ r ∈ range d,
      ∑ i ∈ range n, (if i % d = r then a i else 0) := by
    rw [sum_comm (s := range d)]
    simp [mem_range, Nat.mod_lt _ hd]
  rw [bundle, Real.log_prod (fun _ _ => (C_pos hz ((one_div _).symm.trans_le ht) _).ne'),
    hs, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans (sum_le_sum (g := fun _ => (2 : ℝ)) ?_) ?_
  · intro r hr
    apply (lane_boundary x l hz ht (mem_range.mp hr) n).trans
    linarith [show (0 : ℝ) ≤ (1 / 2) ^ (lane (segment x l n) d r).length by positivity]
  · simp [mul_comm]

/-- The five families of path matchings with their multiplicities. -/
def B (z : ℝ) (w : List Bool) :=
  bundle z w 1 ^ 2 * bundle z w 2 * bundle (cubic z) w 1 ^ 5 *
    bundle (cubic z) w 5 ^ 2 * bundle (cubic z) w 7

private theorem cubic_small (ht : 1 / z ^ 2 ≤ 1 / 5) : 1 / cubic z ^ 2 ≤ 1 / 5 := by
  rw [← tau_inv_sq]
  exact (tau_le_self (by positivity)).trans ht

theorem B_pos (hz : 0 < z) (ht : 1 / z ^ 2 ≤ 1 / 5) (w : List Bool) :
    0 < B z w := by
  have h := bundle_pos hz ht w
  have h' := bundle_pos (cubic_pos hz) (cubic_small ht) w
  exact mul_pos (mul_pos (mul_pos (mul_pos (pow_pos (h 1) _) (h 2))
    (pow_pos (h' 1) _)) (pow_pos (h' 5) _)) (h' 7)

theorem log_B (hz : 0 < z) (ht : 1 / z ^ 2 ≤ 1 / 5) (w : List Bool) :
    Real.log (B z w) =
      2 * Real.log (bundle z w 1) + Real.log (bundle z w 2) +
        5 * Real.log (bundle (cubic z) w 1) + 2 * Real.log (bundle (cubic z) w 5) +
        Real.log (bundle (cubic z) w 7) := by
  have h := bundle_pos hz ht w
  have h' := bundle_pos (cubic_pos hz) (cubic_small ht) w
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h' 1
  have h₄ := h' 5
  have h₅ := h' 7
  unfold B
  repeat rw [Real.log_mul (by positivity) (by positivity)]
  norm_num [Real.log_pow]

theorem total (hz : 0 < z) (ht : 1 / z ^ 2 ≤ 1 / 5) (n : ℕ) :
    |27 * n * Real.log (phi z) - Real.log (B z (segment x l n)) -
      ∑ i ∈ range n, L (1 / z ^ 2) x (l + i)| ≤ 52 := by
  have h (d : ℕ) (hd : 0 < d) := boundary x l hz ht hd n
  have h' (d : ℕ) (hd : 0 < d) := boundary x l (cubic_pos hz) (cubic_small ht) hd n
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h' 1 (by decide)
  have h₄ := h' 5 (by decide)
  have h₅ := h' 7 (by decide)
  have hK : Real.log (cubic z) + K (tau (1 / z ^ 2)) = 3 * Real.log (phi z) := by
    rw [log_cubic hz, log_phi hz]
    linarith [K_eq (show 0 ≤ 1 / z ^ 2 by positivity)]
  have hk := log_phi hz
  rw [log_B hz ht]
  simp only [L, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul, ← tau_inv_sq, Nat.cast_one, Nat.cast_ofNat, abs_le] at h₁ h₂ h₃ h₄ h₅ ⊢
  constructor <;> linarith only [h₁, h₂, h₃, h₄, h₅, congrArg ((n : ℝ) * ·) hK,
    congrArg ((n : ℝ) * ·) hk]

theorem total_period (hz : 0 < z) (ht : 1 / z ^ 2 ≤ 1 / 5) (p : ℕ) :
    |27 * p * Real.log (phi z) - Real.log (B z (segment x 0 p)) -
      D (1 / z ^ 2) x p| ≤ 52 := by
  simpa [D] using total x 0 hz ht p

end JSR.Path
