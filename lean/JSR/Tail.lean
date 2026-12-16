import JSR.AnalyticPaths
import JSR.Runs
import JSR.Locality

/-!
# The Taylor remainder on an interval

The absolute coefficient majorant and locality bound the contribution of
degree `n` to a difference of interval sums by `66 n (5t)^n`. For `n ≥ 8`
we sum a geometric majorant, independent of the interval length.
-/

noncomputable section

open Finset JSR.Majorant

namespace JSR.Gap

open PowerSeries

variable {t : ℝ} (x : Seq) (i : ℤ)

private lemma bound_two : Bound 2 2 := by simpa [map_ofNat] using bound_C 2
private lemma bound_five : Bound 5 5 := by simpa [map_ofNat] using bound_C 5

private lemma deficit_bound (j : ℤ) : Bound (K - g x j i) 1 :=
  (K_bound.sub (g_bound x j i)).mono (by norm_num)

theorem localSeries_bound : Bound (localSeries x i) 11 := by
  have h := deficit_bound x i
  exact (((bound_two.mul (h 1)).add (h 2)).add
    ((((bound_five.mul (h 1)).add (bound_two.mul (h 5))).add (h 7)).subst
      (T_bound bound_X constantCoeff_X) T_const)).mono (by norm_num)

theorem S_bound_all (p n : ℕ) : |(S x p n : ℝ)| ≤ p * 11 * 5 ^ n := by
  simp only [S, block, Rat.cast_sum]
  apply (abs_sum_le_sum_abs ..).trans
  simpa [mul_assoc, a] using sum_le_sum (s := range p) (fun i _ =>
    (localSeries_bound x i).coeff_le n)

theorem S_bound (p n : ℕ) (_hn : 1 ≤ n) (_hn' : n ≤ 7) :
    |(S x p n : ℝ)| ≤ p * 11 * 5 ^ n := S_bound_all x p n

theorem g_zero (j : ℤ) : constantCoeff (g x j i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, g, coeff_mk,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_logOf (ratio_const ..)]

theorem localSeries_zero : constantCoeff (localSeries x i) = 0 := by
  have h : MvPowerSeries.constantCoeff (T X) = 0 := T_const
  unfold localSeries
  rw [map_add, constantCoeff_eq, constantCoeff_eq, constantCoeff_subst_eq_zero h _ (by simp [g_zero, K_zero]),
    ← constantCoeff_eq]
  simp [g_zero, K_zero]

private lemma value_two (t : ℝ) : value t 2 = 2 := by
  have h := value_C t 2
  rw [map_ofNat] at h
  exact h.trans (by norm_num)
private lemma value_five (t : ℝ) : value t 5 = 5 := by
  have h := value_C t 5
  rw [map_ofNat] at h
  exact h.trans (by norm_num)

private lemma value_deficit (ht₀ : 0 ≤ t) (ht : |t| < 1 / 5) (j : ℤ) :
    value t (K - g x j i) = JSR.K t - Path.g t x j i := by
  rw [value_sub ht K_bound (g_bound x j i), value_g _ _ _ ht, value_K ht₀ ht]

theorem value_localSeries (ht₀ : 0 ≤ t) (ht : t < 1 / 5) :
    value t (localSeries x i) = Path.L t x i := by
  have h := deficit_bound x i
  have h₀ := (abs_of_nonneg ht₀).trans_lt ht
  have h₁ := (abs_of_nonneg (tau_nonneg ht₀)).trans_lt ((tau_le_self ht₀).trans_lt ht)
  have hT : value t (T X) = tau t := by rw [value_T h₀ bound_X constantCoeff_X, value_X]
  have hT' := T_bound bound_X constantCoeff_X
  have e := ((bound_five.mul (h 1)).add (bound_two.mul (h 5))).add (h 7)
  rw [localSeries, value_add h₀ ((bound_two.mul (h 1)).add (h 2)) (e.subst hT' T_const),
    value_subst h₀ e hT' T_const (by rwa [hT]), hT,
    value_add h₀ (bound_two.mul (h 1)) (h 2), value_mul h₀ bound_two (h 1),
    value_add h₁ ((bound_five.mul (h 1)).add (bound_two.mul (h 5))) (h 7),
    value_add h₁ (bound_five.mul (h 1)) (bound_two.mul (h 5)),
    value_mul h₁ bound_five (h 1), value_mul h₁ bound_two (h 5)]
  simp only [value_two, value_five, value_deficit x i ht₀ h₀,
    value_deficit x i (tau_nonneg ht₀) h₁, Path.L]

theorem hasSum_localSeries (ht₀ : 0 ≤ t) (ht : t < 1 / 5) :
    HasSum (fun n => a (localSeries x i) n * t ^ n) (Path.L t x i) := by
  rw [← value_localSeries x i ht₀ ht]
  exact (localSeries_bound x i).hasSum ((abs_of_nonneg ht₀).trans_lt ht)

end JSR.Gap

namespace JSR.Path

open JSR.Gap

variable {t : ℝ}

private def term (t : ℝ) (x : Seq) (i : ℤ) (n : ℕ) :=
  a (localSeries x i) (n+8) * t ^ (n+8)

private theorem rem_series (ht : 0 < t) (ht' : t ≤ 1 / 2 ^ 35) (x : Seq) (i : ℤ) :
    HasSum (term t x i) (rem t x i) := by
  have hp : poly t x i = ∑ n ∈ range 8, a (localSeries x i) n * t ^ n := by
    rw [poly, show Icc (1 : ℕ) 7 = Ico 1 8 by decide, sum_Ico_eq_sub _ (by decide)]
    simp only [sum_range_one, pow_zero, a, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      localSeries_zero, Rat.cast_zero, mul_zero, sub_zero]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  apply (hasSum_nat_add_iff (f := fun n => a (localSeries x i) n * t ^ n) 8).mpr
  rw [rem, hp, sub_add_cancel]
  exact hasSum_localSeries x i ht.le (ht'.trans_lt (by norm_num))

private theorem term_le (ht : 0 < t) (x : Seq) (i : ℤ) (n : ℕ) :
    |term t x i n| ≤ 11 * (5 * t) ^ (n+8) := by
  simpa only [term, Real.norm_eq_abs, abs_of_pos ht] using
    (localSeries_bound x i).term_le t (n+8)

private theorem majorize {f : ℕ → ℝ} {r : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 2 ^ 35)
    (hs : HasSum f r) (hf : ∀ n, |f n| ≤ 66 * (n + 8 : ℝ) * (5 * t) ^ (n+8)) :
    |r| ≤ tailBound t := by
  have h : 2 * (5 * t) < 1 := by linarith
  have hsum := (hasSum_geometric_of_lt_one (by positivity) h).mul_left (66 * 8 * (5*t)^8)
  refine le_trans (hs.norm_le_of_bounded hsum ?_) ?_
  · intro n
    have hn : (n : ℝ) + 8 ≤ 8 * 2 ^ n := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [pow_succ]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Real.norm_eq_abs]
    apply (hf n).trans
    calc
      _ ≤ 66 * (8 * 2 ^ n) * (5 * t) ^ (n+8) := by gcongr
      _ = _ := by rw [pow_add, mul_pow (2 : ℝ)]; ring
  · rw [← div_eq_mul_inv, div_le_iff₀ (by linarith), tailBound, mul_pow]
    calc
      _ = (66 * 8 * 5 ^ 8) * t ^ 8 := by ring
      _ ≤ (2 ^ 28 * (1 - 2 * (5 * t))) * t ^ 8 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

theorem rem_le (x : Seq) (i : ℤ) (ht : 0 < t) (ht' : t ≤ 1 / 2 ^ 35) :
    |rem t x i| ≤ 2 ^ 28 * t ^ 8 := by
  apply majorize ht ht' (rem_series ht ht' x i)
  intro n
  exact (term_le ht x i n).trans (mul_le_mul_of_nonneg_right
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))

theorem interval_rem_le (x y : Seq) (l : ℤ) (p : ℕ) (ht : 0 < t) (ht' : t ≤ 1 / 2 ^ 35)
    (hxy : ∀ k : ℕ, k < p → x (l+k) = y (l+k)) :
    |∑ k ∈ range p, (rem t x (l+k) - rem t y (l+k))| ≤ 2 ^ 28 * t ^ 8 := by
  apply majorize ht ht' (hasSum_sum (fun k (_ : k ∈ range p) =>
    (rem_series ht ht' x (l+k)).sub (rem_series ht ht' y (l+k))))
  intro n
  let m := 3 * (n+8)
  have he : ∑ k ∈ range p, (term t x (l+k) n - term t y (l+k) n) =
      ∑ k ∈ range (min p m), (term t x (l+k) n - term t y (l+k) n) := by
    symm
    refine sum_subset (range_mono (min_le_left ..)) ?_
    intro k hk hk'
    simp only [mem_range, m] at hk hk'
    have h := coeff_localSeries_local (x := x) (y := y) (i := l + k) (j := l + k)
      (n+8) (fun a ha => by
        rw [show l + k - a = l + ↑(k - a : ℕ) by omega]
        exact hxy _ (by omega))
    simp only [term, a, h, sub_self]
  rw [he]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_card_nsmul _ _ (22 * (5*t) ^ (n+8)) ?_).trans ?_
  · intro k _
    refine (abs_sub ..).trans ?_
    linarith only [term_le ht x (l+k) n, term_le ht y (l+k) n]
  · rw [card_range, nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (min_le_right p m)) (by positivity)) ?_
    unfold m
    push_cast
    exact le_of_eq (by ring)

theorem tail_estimate (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1 / 2 ^ 35) : TailEstimate t := by
  refine ⟨fun x i => rem_le x i ht ht', fun x y l p hxy => ?_⟩
  rw [intervalSum, intervalSum, ← sum_sub_distrib]
  exact interval_rem_le x y l p ht ht' hxy

/-- In a short period, each of the at most six later coefficients can
cost at most half of the first nonzero monomial's unit weight. -/
theorem short_poly (a : ℕ → ℝ) (n : ℕ) (h : 1 ≤ n) (h' : n ≤ 6)
    (hz : ∀ k, 1 ≤ k → k < n → a k = 0) (ha : 4 ≤ a n)
    (hb : ∀ k, n < k → k ≤ 7 → |a k| ≤ 2^34)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2^35) :
    2^14 * t^7 ≤ ∑ k ∈ Finset.Icc 1 7, t^k * a k := by
  have ht₁ : t ≤ 1 := ht'.trans (by norm_num)
  have hn : n ∈ Icc 1 7 := mem_Icc.mpr ⟨h, by omega⟩
  have hterm (k : ℕ) (hk : k ∈ (Icc 1 7).erase n) : -(t^n / 2) ≤ t^k * a k := by
    obtain ⟨hne,hk⟩ := mem_erase.mp hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hz k hl hlt, mul_zero]
      exact neg_nonpos.mpr (by positivity)
    · have hp : t^k ≤ t^n * t := by
        rw [← pow_succ]
        exact pow_le_pow_of_le_one ht.le ht₁ hgt
      have he : t^k * 2^34 ≤ t^n / 2 := by
        have := mul_le_mul_of_nonneg_left ht' (pow_nonneg ht.le n)
        linarith
      linarith [mul_le_mul_of_nonneg_left (abs_le.mp (hb k hgt hu)).1 (pow_nonneg ht.le k)]
  have hs := sum_le_sum hterm
  rw [sum_const, card_erase_of_mem hn, show (Icc (1 : ℕ) 7).card = 7 by decide,
    nsmul_eq_mul] at hs
  norm_num only [Nat.cast_ofNat, Nat.reduceSub] at hs
  have hpow : 2^14 * t^7 ≤ t^n := by
    have hp : t^7 ≤ t^n * t := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one ht.le ht₁ (by omega)
    linarith [mul_le_mul_of_nonneg_left ht' (pow_nonneg ht.le n), pow_pos ht n]
  rw [← add_sum_erase _ _ hn]
  linarith [mul_le_mul_of_nonneg_left ha (pow_nonneg ht.le n)]

end JSR.Path
