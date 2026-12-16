import JSR.Evaluation

/-! # Identification of the logarithmic series with the path limit -/

noncomputable section
namespace JSR.Gap

open Finset PowerSeries Filter Topology JSR.Majorant

variable {t : ℝ} {f : Series}

lemma inv_congr_dvd {g : Series} {n : ℕ} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (h : X ^ n ∣ f - g) : X ^ n ∣ f⁻¹ - g⁻¹ := by
  have e : f⁻¹ - g⁻¹ = -(f - g) * f⁻¹ * g⁻¹ := by
    rw [neg_mul, sub_mul, PowerSeries.mul_inv_cancel _ (by simp [hf]), neg_mul, sub_mul,
      one_mul, mul_right_comm g, PowerSeries.mul_inv_cancel _ (by simp [hg])]
    ring
  rw [e]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_neg.mpr h) _) _

lemma coeff_log_congr {g : Series} {n : ℕ} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (h : X ^ (n + 1) ∣ f - g) : coeff n (logOf f) = coeff n (logOf g) := by
  rw [logOf_eq, logOf_eq, coeff_subst_range (by simp [hf] : constantCoeff (f - 1) = 0),
    coeff_subst_range (by simp [hg] : constantCoeff (g - 1) = 0)]
  refine sum_congr rfl fun k _ => ?_
  have h' := sub_dvd_pow_sub_pow (f - 1) (g - 1) k
  rw [sub_sub_sub_cancel_right] at h'
  have he := X_pow_dvd_iff.mp (h.trans h') n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at he
  rw [he]

variable (x : Seq) (j i : ℤ)

theorem ratio_stable (n N : ℕ) (h : n ≤ N) :
    X ^ (n + 1) ∣ ratio x j N i - ratio x j n i := by
  induction n generalizing N i with
  | zero => rw [pow_one]; exact X_dvd_iff.mpr (by simp [ratio_const])
  | succ n ih =>
    cases N with
    | zero => omega
    | succ N =>
      have h' := inv_congr_dvd (ratio_const ..) (ratio_const ..)
        (ih (i-j) N (by omega))
      rw [ratio, ratio, sub_sub_sub_cancel_left, ← mul_sub, ← mul_sub, pow_succ']
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (dvd_sub_comm.mp h') _)

theorem g_approx : Approx (fun N => logOf (ratio x j N i)) (g x j i) := by
  intro n N h
  rw [g, coeff_mk]
  exact coeff_log_congr (ratio_const ..) (ratio_const ..) (ratio_stable x j i n N h.le)

lemma pair_abs (x : Seq) (j i : ℤ) : |(pair x j i : ℝ)| = 1 := by
  unfold pair
  cases x i <;> cases x (i+j) <;> norm_num

theorem ratio_bound (n : ℕ) : Bound (ratio x j n i - 1) (1 / 3) := by
  induction n generalizing i with
  | zero => simpa [ratio] using (bound_zero.mono (show (0 : ℝ) ≤ 1 / 3 by norm_num))
  | succ n ih =>
    rw [ratio, sub_right_comm, sub_self, zero_sub]
    exact (bound_X.mul ((bound_C _).mul
      ((ih _).inv (ratio_const ..) (by norm_num)))).neg.mono (by rw [pair_abs]; norm_num)

theorem log_ratio_bound (n : ℕ) : Bound (logOf (ratio x j n i)) (1 / 2) :=
  ((ratio_bound x j i n).logOf (ratio_const ..) (by norm_num)).mono (by norm_num)

theorem g_bound : Bound (g x j i) (1 / 2) :=
  (g_approx x j i).bound (log_ratio_bound x j i)

lemma cast_sign (s : Bool) : (sign ℚ s : ℝ) = sign ℝ s := by cases s <;> simp

lemma value_ratio (ht : |t| < 1 / 5) (n : ℕ) :
    value t (ratio x j n i) = Path.approxRatio t x j i n := by
  induction n generalizing i with
  | zero => simp [ratio]
  | succ n ih =>
    let h := ratio_bound x j (i-j) n
    let hi := h.inv (ratio_const ..) (by norm_num)
    rw [ratio, Path.approxRatio_succ, value_sub ht bound_one
      (bound_X.mul ((bound_C _).mul hi)), value_mul ht bound_X ((bound_C _).mul hi),
      value_mul ht (bound_C _) hi, value_C, value_one, value_X, value_inv ht h (ratio_const ..)
        (by norm_num), ih]
    simp only [pair, sub_add_cancel, Rat.cast_mul, cast_sign]
    ring

theorem value_g (ht : |t| < 1 / 5) : value t (g x j i) = Path.g t x j i := by
  have h := (g_approx x j i).tendsto (log_ratio_bound x j i) ht
  have h' := (Path.tendsto_approxRatio x j i ht.le).log (Path.xi_pos x j i ht.le).ne'
  exact tendsto_nhds_unique h (h'.congr (fun n => by
    rw [value_logOf ht (ratio_bound x j i n) (ratio_const ..) (by norm_num), value_ratio _ _ _ ht]))

lemma T_bound (hf : Bound f (1 / 5)) (h₀ : constantCoeff f = 0) :
    Bound (T f) (1 / 5) := by
  have h : Bound (1 + f - 1) (1 / 5) := by simpa using hf
  rw [T, ← PowerSeries.inv_pow]
  exact ((hf.pow 3).mul ((h.inv (by simp [h₀]) (by norm_num)).pow 2)).mono (by norm_num)

lemma value_T (ht : |t| < 1 / 5) (hf : Bound f (1 / 5)) (h₀ : constantCoeff f = 0) :
    value t (T f) = tau (value t f) := by
  have h : Bound (1 + f - 1) (1 / 5) := by simpa using hf
  have h' : constantCoeff (1 + f) = 1 := by simp [h₀]
  rw [T, ← PowerSeries.inv_pow, value_mul ht (hf.pow 3) ((h.inv h' (by norm_num)).pow 2),
    value_pow ht hf, value_pow ht (h.inv h' (by norm_num)), value_inv ht h h' (by norm_num),
    value_add ht bound_one hf, value_one, tau, inv_pow, div_eq_mul_inv]

lemma T_iterate_const (n : ℕ) : constantCoeff (T^[n] X) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply']; simp [T, ih]

lemma T_iterate_bound (n : ℕ) : Bound (T^[n] X) (1 / 5) := by
  induction n with
  | zero => exact bound_X
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact T_bound ih (T_iterate_const _)

lemma value_T_iterate (ht : |t| < 1 / 5) (n : ℕ) :
    value t (T^[n] X) = tau^[n] t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      value_T ht (T_iterate_bound _) (T_iterate_const _), ih]

lemma T_iterate_dvd (n : ℕ) : X ^ (n + 1) ∣ T^[n] X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', T]
    apply dvd_mul_of_dvd_left
    refine dvd_trans ?_ (pow_dvd_pow_of_dvd ih 3)
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)

def partialK (N : ℕ) : Series :=
  ∑ k ∈ range N, PowerSeries.C ((3 : ℚ) ^ (k + 1))⁻¹ * logOf (1 + T^[k] X)

lemma K_approx : Approx partialK K := by
  intro n N hn
  rw [partialK, map_sum, K, coeff_mk]
  simp only [coeff_C_mul, div_eq_inv_mul]
  symm
  refine sum_subset (range_mono hn.le) ?_
  intro k _ hk
  have h : X ^ (n + 1) ∣ 1 + T^[k] X - 1 := by
    rw [add_sub_cancel_left]
    exact (pow_dvd_pow _ (by rw [mem_range] at hk; omega)).trans (T_iterate_dvd k)
  rw [coeff_log_congr (by simp [T_iterate_const]) (by simp) h]
  simp [logOf_eq]

lemma log_iterate_bound (k : ℕ) : Bound (logOf (1 + T^[k] X)) (1 / 4) := by
  have h : Bound (1 + T^[k] X - 1) (1 / 5) := by simpa using T_iterate_bound k
  exact (h.logOf (by simp [T_iterate_const]) (by norm_num)).mono (by norm_num)

lemma partialK_bound (N : ℕ) : Bound (partialK N) (1 / 8) := by
  have h (k : ℕ) (_ : k ∈ range N) := (bound_C ((3 : ℚ) ^ (k+1))⁻¹).mul (log_iterate_bound k)
  apply (bound_sum h).mono
  have hm := (hasSum_geometric_of_lt_one (r := (1/3 : ℝ)) (by norm_num)
    (by norm_num)).mul_right (1 / 12)
  refine le_trans (sum_le_sum ?_) ((hm.summable.sum_le_tsum (range N)
      (fun n _ => by positivity)).trans (hm.tsum_eq.trans_le (by norm_num)))
  intro n _
  push_cast
  rw [abs_of_pos (by positivity), pow_succ, div_pow, one_pow]
  exact le_of_eq (by field_simp; norm_num)

theorem K_bound : Bound K (1 / 8) := K_approx.bound partialK_bound

theorem value_K (ht₀ : 0 ≤ t) (ht : |t| < 1 / 5) : value t K = JSR.K t := by
  refine tendsto_nhds_unique (K_approx.tendsto partialK_bound ht)
    ((hasSum_K ht₀).tendsto_sum_nat.congr ?_)
  intro N
  have h (k : ℕ) (_ : k ∈ range N) := (bound_C ((3 : ℚ) ^ (k+1))⁻¹).mul (log_iterate_bound k)
  rw [partialK, value_sum ht h]
  refine sum_congr rfl fun k _ => ?_
  have h' : Bound (1 + T^[k] X - 1) (1 / 5) := by simpa using T_iterate_bound k
  rw [value_mul ht (bound_C _) (log_iterate_bound k), value_C, value_logOf ht h'
    (by simp [T_iterate_const]) (by norm_num), value_add ht bound_one (T_iterate_bound _),
    value_one, value_T_iterate ht, Kterm]
  push_cast
  rw [div_pow, one_pow, pow_succ]
  field_simp

end JSR.Gap
