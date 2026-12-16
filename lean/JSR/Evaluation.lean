import JSR.Majorant

/-! # Evaluation of the majorized series in the open interval -/

noncomputable section
namespace JSR.Majorant

open Finset PowerSeries Filter Topology

def value (t : ℝ) (f : Series) : ℝ := ∑' n, a f n * t ^ n

variable {f g : Series} {b c t : ℝ}

lemma Bound.term_le (hf : Bound f b) (t : ℝ) (n : ℕ) :
    ‖a f n * t ^ n‖ ≤ b * (5 * |t|) ^ n := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf.coeff_le n) (by positivity)

lemma Bound.summable_norm (hf : Bound f b) (ht : |t| < 1 / 5) :
    Summable (fun n => ‖a f n * t ^ n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hf.term_le _)
    ((summable_geometric_of_lt_one (by positivity : 0 ≤ 5 * |t|) (by linarith)).mul_left b)

lemma Bound.hasSum (hf : Bound f b) (ht : |t| < 1 / 5) :
    HasSum (fun n => a f n * t ^ n) (value t f) := (hf.summable_norm ht).of_norm.hasSum

lemma Bound.value_le (hf : Bound f b) (ht : |t| < 1 / 5) : |value t f| ≤ b := by
  have h := (hf.hasSum ht).tendsto_sum_nat.abs
  refine le_of_tendsto h (Eventually.of_forall fun N => ?_)
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans (sum_le_sum ?_) (hf N)
  intro i _
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht.le i) (abs_nonneg _)

lemma Approx.tendsto {F : ℕ → Series} (h : Approx F f) (hb : ∀ N, Bound (F N) b)
    (ht : |t| < 1 / 5) : Tendsto (fun N => value t (F N)) atTop (𝓝 (value t f)) := by
  apply tendsto_tsum_of_dominated_convergence (f := fun N i => a (F N) i * t ^ i)
    (g := fun i => a f i * t ^ i)
    ((summable_geometric_of_lt_one (by positivity : 0 ≤ 5 * |t|) (by linarith)).mul_left b)
  · intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with N hN
    simp only [a, h i N hN]
  · exact Eventually.of_forall fun N => (hb N).term_le t

@[simp] lemma value_zero (t : ℝ) : value t 0 = 0 := by simp [value, a]

@[simp] lemma value_one (t : ℝ) : value t 1 = 1 := by
  simp [value, a, coeff_one, apply_ite, ite_mul]

@[simp] lemma value_X (t : ℝ) : value t X = t := by
  simp [value, a, coeff_X, apply_ite, ite_mul]

@[simp] lemma value_C (t : ℝ) (q : ℚ) : value t (PowerSeries.C q) = q := by
  simp [value, a, coeff_C, apply_ite, ite_mul]

lemma value_add (ht : |t| < 1 / 5) (hf : Bound f b) (hg : Bound g c) :
    value t (f + g) = value t f + value t g := by
  exact ((hf.add hg).hasSum ht).unique (by
    simpa [a, add_mul] using (hf.hasSum ht).add (hg.hasSum ht))

lemma value_sub (ht : |t| < 1 / 5) (hf : Bound f b) (hg : Bound g c) :
    value t (f - g) = value t f - value t g := by
  exact ((hf.sub hg).hasSum ht).unique (by
    simpa [a, sub_mul] using (hf.hasSum ht).sub (hg.hasSum ht))

lemma value_mul (ht : |t| < 1 / 5) (hf : Bound f b) (hg : Bound g c) :
    value t (f * g) = value t f * value t g := by
  rw [value, value, value, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (hf.summable_norm ht) (hg.summable_norm ht)]
  apply tsum_congr
  intro n
  rw [a_mul, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.mp hp, pow_add]
  ring

lemma value_pow (ht : |t| < 1 / 5) (hf : Bound f b) (n : ℕ) :
    value t (f ^ n) = value t f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, value_mul ht (hf.pow _) hf, ih, pow_succ]

lemma value_inv (ht : |t| < 1 / 5) (hf : Bound (f - 1) b) (h₀ : constantCoeff f = 1)
    (hb : b < 1) : value t (f⁻¹) = (value t f)⁻¹ := by
  have h : Bound f (b + 1) := by simpa using hf.add bound_one
  have he := value_mul ht h (hf.inv h₀ hb)
  rw [PowerSeries.mul_inv_cancel _ (by simp [h₀]), value_one] at he
  exact eq_inv_of_mul_eq_one_right he.symm

lemma value_sum (ht : |t| < 1 / 5) {ι : Type*} {s : Finset ι} {F : ι → Series} {B : ι → ℝ}
    (h : ∀ i ∈ s, Bound (F i) (B i)) :
    value t (∑ i ∈ s, F i) = ∑ i ∈ s, value t (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ k ∈ s, Bound (F k) (B k) := fun k hk => h k (mem_insert_of_mem hk)
    rw [sum_insert hi, sum_insert hi, value_add ht (h i (mem_insert_self ..)) (bound_sum hs), ih hs]

lemma value_polySub (ht : |t| < 1 / 5) (hg : Bound g c) (f : Series) (N : ℕ) :
    value t (polySub f g N) = ∑ n ∈ range N, a f n * value t g ^ n := by
  have h (n : ℕ) (_ : n ∈ range N) := (bound_C (coeff n f)).mul (hg.pow n)
  rw [polySub, value_sum ht h]
  refine sum_congr rfl fun n _ => ?_
  rw [value_mul ht (bound_C _) (hg.pow _), value_C, value_pow ht hg, a]

lemma value_subst (ht : |t| < 1 / 5) (hf : Bound f b) (hg : Bound g (1 / 5))
    (h₀ : constantCoeff g = 0) (he : |value t g| < 1 / 5) :
    value t (f.subst g) = value (value t g) f := by
  have h := (approx_polySub h₀ f).tendsto
    (fun N => (bound_polySub hg f N).mono (hf N)) ht
  simp only [value_polySub ht hg] at h
  exact tendsto_nhds_unique h (hf.hasSum he).tendsto_sum_nat

lemma value_logOf (ht : |t| < 1 / 5) (hf : Bound (f - 1) b)
    (h₀ : constantCoeff f = 1) (hb : b < 1) :
    value t (logOf f) = Real.log (value t f) := by
  have h := (approx_polySub (by simp [h₀] : constantCoeff (f - 1) = 0)
    (PowerSeries.log ℚ)).tendsto (bound_log_poly hf hb) ht
  simp only [value_polySub ht hf] at h
  have hv : Bound f (b + 1) := by simpa using hf.add bound_one
  have h' := (Real.hasSum_pow_div_log_of_abs_lt_one
    (x := -value t (f - 1)) (by rw [abs_neg]; exact (hf.value_le ht).trans_lt hb)).neg
  rw [neg_neg, sub_neg_eq_add, show 1 + value t (f - 1) = value t f by
      rw [value_sub ht hv bound_one, value_one]; ring] at h'
  refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr h)
    (h'.tendsto_sum_nat.congr ?_)
  intro N
  rw [sum_range_succ', show a (PowerSeries.log ℚ) 0 = 0 by simp [a], zero_mul, add_zero]
  refine sum_congr rfl fun n _ => ?_
  rw [a_log, neg_eq_neg_one_mul (value t _), mul_pow, pow_succ (-1 : ℝ)]
  ring

end JSR.Majorant
