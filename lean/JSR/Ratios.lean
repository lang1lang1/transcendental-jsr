import JSR.Paths
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Ratios of consecutive matching sums

Words in the quotient recursion run backwards from the most recent site.
Reversal invariance of the partition function gives the chronological version.
-/

noncomputable section
namespace JSR.Path

open Filter Topology

section Field

variable {𝕜 : Type*} [NormedField 𝕜] {t : 𝕜}

def ratio (t : 𝕜) : List Bool → 𝕜
  | [] | [_] => 1
  | x :: y :: w => 1 - t * sign 𝕜 x * sign 𝕜 y / ratio t (y :: w)

@[simp] theorem norm_sign (x : Bool) : ‖sign 𝕜 x‖ = 1 := by
  cases x <;> simp

private theorem lower_norm {a : 𝕜} (ha : ‖a - 1‖ ≤ 1 / 3) : 2 / 3 ≤ ‖a‖ := by
  have h := norm_sub_norm_le (1 : 𝕜) a
  rw [norm_one, norm_sub_rev] at h
  linarith

theorem norm_ratio_sub_one (ht : ‖t‖ ≤ 1 / 5) (w : List Bool) :
    ‖ratio t w - 1‖ ≤ 1 / 3 := by
  induction w using List.twoStepInduction with
  | nil | singleton => norm_num [ratio]
  | cons_cons x y w _ ih =>
    rw [ratio, sub_right_comm, sub_self, zero_sub, norm_neg, norm_div]
    simp only [norm_mul, norm_sign, mul_one]
    have h := lower_norm (ih y)
    exact (div_le_iff₀ (by linarith : 0 < ‖ratio t (y :: w)‖)).mpr (by linarith)

theorem ratio_ne_zero (ht : ‖t‖ ≤ 1 / 5) (w : List Bool) : ratio t w ≠ 0 := by
  apply norm_pos_iff.mp
  exact lt_of_lt_of_le (by norm_num) (lower_norm (norm_ratio_sub_one ht w))

theorem F_eq_ratio_mul (ht : ‖t‖ ≤ 1 / 5) (x : Bool) (w : List Bool) :
    F t (x :: w) = ratio t (x :: w) * F t w := by
  induction w generalizing x with
  | nil => simp [ratio]
  | cons y w ih =>
    rw [F_cons_cons, ratio, ih y]
    have h := ratio_ne_zero ht (y :: w)
    field_simp

theorem F_ne_zero (ht : ‖t‖ ≤ 1 / 5) (w : List Bool) : F t w ≠ 0 := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [F_eq_ratio_mul ht]
    exact mul_ne_zero (ratio_ne_zero ht _) ih

theorem ratio_eq_div (ht : ‖t‖ ≤ 1 / 5) (w : List Bool) (x : Bool) :
    ratio t (x :: w.reverse) = F t (w ++ [x]) / F t w := by
  rw [eq_div_iff (F_ne_zero ht _), ← F_reverse t (w ++ [x]), List.reverse_append,
    List.reverse_singleton, List.singleton_append, F_eq_ratio_mul ht, F_reverse]

end Field

theorem norm_log_ratio_le {t : ℂ} (ht : ‖t‖ ≤ 1 / 5) (w : List Bool) :
    ‖Complex.log (ratio t w)‖ ≤ Real.log (3 / 2) := by
  have h : ‖1 - ratio t w‖ ≤ 1 / 3 := (norm_sub_rev ..).trans_le (norm_ratio_sub_one ht w)
  have h₁ := Complex.hasSum_taylorSeries_neg_log' (h.trans_lt (by norm_num))
  have h₂ := Real.hasSum_pow_div_log_of_abs_lt_one (x := 1/3) (by norm_num)
  have he := h₁.norm_le_of_bounded h₂ (by
    intro n
    rw [norm_div, norm_pow, ← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h _) (by positivity))
  rw [sub_sub_cancel, norm_neg, ← Real.log_inv, show ((1 : ℝ) - 1 / 3)⁻¹ = 3 / 2 by norm_num] at he
  exact he

variable {t : ℝ}

theorem ratio_bounds (ht : |t| ≤ 1 / 5) (w : List Bool) :
    2 / 3 ≤ ratio t w ∧ ratio t w ≤ 4 / 3 := by
  have h := norm_ratio_sub_one (t := t) ht w
  rw [Real.norm_eq_abs, abs_le] at h
  constructor <;> linarith

theorem ratio_pos (ht : |t| ≤ 1 / 5) (w : List Bool) : 0 < ratio t w :=
  lt_of_lt_of_le (by norm_num) (ratio_bounds ht w).1

theorem F_pos (ht : |t| ≤ 1 / 5) (w : List Bool) : 0 < F t w := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [F_eq_ratio_mul ht]
    exact mul_pos (ratio_pos ht _) ih

theorem C_pos {z : ℝ} (hz : 0 < z) (ht : (z ^ 2)⁻¹ ≤ 1 / 5) (w : List Bool) :
    0 < C z w := by
  rw [C_eq_mul_F hz.ne']
  exact mul_pos (pow_pos hz _) (F_pos ((abs_of_pos (by positivity)).trans_le ht) w)

/-- Most recent site first, with `n` sampled edges. -/
def history (x : ℤ → Bool) (j : ℤ) : ℕ → ℤ → List Bool
  | 0, i => [x i]
  | n + 1, i => x i :: history x j n (i - j)

def approxRatio (t : ℝ) (x : ℤ → Bool) (j i : ℤ) (n : ℕ) :=
  ratio t (history x j n i)

@[simp] theorem approxRatio_zero (t : ℝ) (x : ℤ → Bool) (j i : ℤ) :
    approxRatio t x j i 0 = 1 := rfl

theorem approxRatio_succ (t : ℝ) (x : ℤ → Bool) (j i : ℤ) (n : ℕ) :
    approxRatio t x j i (n + 1) =
      1 - t * sign ℝ (x i) * sign ℝ (x (i - j)) / approxRatio t x j (i - j) n := by
  cases n <;> rfl

private theorem contract (ht : |t| ≤ 1 / 5) (x y : Bool) {a b : ℝ}
    (ha : 2 / 3 ≤ a) (hb : 2 / 3 ≤ b) :
    dist (1 - t * sign ℝ x * sign ℝ y / a) (1 - t * sign ℝ x * sign ℝ y / b) ≤
      dist a b * (1 / 2) := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have h : |t| / (a * b) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [Real.dist_eq, Real.dist_eq, show
    1 - t * sign ℝ x * sign ℝ y / a - (1 - t * sign ℝ x * sign ℝ y / b) =
      (a - b) * (t / (a*b)) * sign ℝ x * sign ℝ y by field_simp; ring]
  simp only [abs_mul, abs_div, abs_of_pos ha', abs_of_pos hb',
    show ∀ s, |sign ℝ s| = 1 from fun s => norm_sign (𝕜 := ℝ) s, mul_one]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

variable (x : ℤ → Bool) (j i : ℤ)

theorem approxRatio_step (ht : |t| ≤ 1 / 5) (n : ℕ) :
    dist (approxRatio t x j i n) (approxRatio t x j i (n + 1)) ≤ 1 / 3 * (1 / 2) ^ n := by
  induction n generalizing i with
  | zero =>
    rw [approxRatio_zero, pow_zero, mul_one, dist_comm, dist_eq_norm]
    exact norm_ratio_sub_one ht _
  | succ n ih =>
    rw [approxRatio_succ t x j i (n + 1), approxRatio_succ t x j i n, pow_succ, ← mul_assoc]
    exact (contract ht _ _ (ratio_bounds ht _).1 (ratio_bounds ht _).1).trans
      (mul_le_mul_of_nonneg_right (ih _) (by norm_num))

/-- The two-sided ratio, obtained by letting the left endpoint tend to the past. -/
def xi (t : ℝ) (x : ℤ → Bool) (j i : ℤ) := limUnder atTop (approxRatio t x j i)

theorem tendsto_approxRatio (ht : |t| ≤ 1 / 5) :
    Tendsto (approxRatio t x j i) atTop (𝓝 (xi t x j i)) := by
  have h := cauchySeq_of_le_geometric (1 / 2) (1 / 3) (by norm_num) (approxRatio_step x j i ht)
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete h)

theorem xi_bounds (ht : |t| ≤ 1 / 5) : 2 / 3 ≤ xi t x j i ∧ xi t x j i ≤ 4 / 3 :=
  isClosed_Icc.mem_of_tendsto (tendsto_approxRatio x j i ht)
    (Eventually.of_forall fun _ => ratio_bounds ht _)

theorem xi_pos (ht : |t| ≤ 1 / 5) : 0 < xi t x j i :=
  lt_of_lt_of_le (by norm_num) (xi_bounds x j i ht).1

theorem xi_eq (ht : |t| ≤ 1 / 5) :
    xi t x j i = 1 - t * sign ℝ (x i) * sign ℝ (x (i - j)) / xi t x j (i - j) := by
  have h := (tendsto_approxRatio x j i ht).comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def, approxRatio_succ] at h
  exact tendsto_nhds_unique h (tendsto_const_nhds.sub
    (tendsto_const_nhds.div (tendsto_approxRatio x j (i - j) ht) (xi_pos x j (i - j) ht).ne'))

theorem xi_unique (ht : |t| ≤ 1 / 5) {u : ℤ → ℝ}
    (hu : ∀ i, 2 / 3 ≤ u i ∧ u i ≤ 4 / 3)
    (he : ∀ i, u i = 1 - t * sign ℝ (x i) * sign ℝ (x (i - j)) / u (i - j)) :
    u i = xi t x j i := by
  have h : ∀ n : ℕ, dist (u i) (xi t x j i) ≤ (1 / 2) ^ n := by
    intro n
    induction n generalizing i with
    | zero =>
      rw [pow_zero, Real.dist_eq, abs_le]
      constructor <;> linarith [hu i, xi_bounds x j i ht]
    | succ n ih =>
      rw [he i, xi_eq x j i ht, pow_succ]
      exact (contract ht _ _ (hu _).1 (xi_bounds x j _ ht).1).trans
        (mul_le_mul_of_nonneg_right (ih _) (by norm_num))
  exact dist_le_zero.mp (ge_of_tendsto
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    (Eventually.of_forall h))

end JSR.Path
