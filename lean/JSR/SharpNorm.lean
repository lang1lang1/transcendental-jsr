import JSR.Canonical

/-!
# Sharp constants for weighted Euclidean norms

In orthonormal coordinates an entry bounded by `w j * B` is bounded
by `√(w i) * √(w j) * B`. Rowwise Cauchy–Schwarz followed by summation
therefore gives a factor of exactly the sum of the weights.
-/

noncomputable section
namespace JSR.Model

open JSR.Path Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem entry_le_opNorm (M : Matrix ι ι ℝ) (i j : ι) : M i j ≤ ‖M‖ := by
  let x : EuclideanSpace ℝ ι := EuclideanSpace.single j 1
  have hx : ‖x‖ = 1 := by simp [x]
  have he : x.ofLp = Pi.single j 1 := PiLp.ofLp_single 2 j 1
  have ht := M.l2_opNorm_mulVec x
  rw [hx, mul_one, he, Matrix.mulVec_single_one] at ht
  exact (Real.le_norm_self (M i j)).trans ((PiLp.norm_apply_le _ i).trans ht)

theorem opNorm_sq_le_sum_sq (M : Matrix ι ι ℝ) :
    ‖M‖ ^ 2 ≤ ∑ i, ∑ j, M i j ^ 2 := by
  have hn : 0 ≤ ∑ i, ∑ j, M i j ^ 2 := by positivity
  rw [← Real.le_sqrt (norm_nonneg _) hn, ← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hn, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    sum_mul]
  refine sum_le_sum fun i _ => ?_
  change ‖(M *ᵥ x.ofLp) i‖ ^ 2 ≤ _
  simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
  exact sum_mul_sq_le_sq_mul_sq univ (M i) x.ofLp

theorem opNorm_le_weighted (M : Matrix ι ι ℝ) (w : ι → ℝ) {B : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hB : 0 ≤ B)
    (h : ∀ i j, |M i j| ≤ Real.sqrt (w i) * Real.sqrt (w j) * B) :
    ‖M‖ ≤ (∑ i, w i) * B := by
  refine le_of_sq_le_sq ((opNorm_sq_le_sum_sq M).trans ?_)
    (mul_nonneg (sum_nonneg (fun i _ => hw i)) hB)
  rw [mul_pow, sq, sum_mul, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun j _ => ?_
  have hs := pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
  rwa [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (hw j)] at hs

theorem weighted_norm [Zero ι] (M : Matrix ι ι ℝ) (w : ι → ℝ) {B : ℝ}
    (hw : ∀ i, 0 < w i) (h : ∀ i j, |M i j| ≤ w j * B) (h₀ : M 0 0 = B) :
    B ≤ ‖diagonal (fun i => Real.sqrt (w i)) * M * diagonal (fun i => (Real.sqrt (w i))⁻¹)‖ ∧
    ‖diagonal (fun i => Real.sqrt (w i)) * M * diagonal (fun i => (Real.sqrt (w i))⁻¹)‖ ≤
      (∑ i, w i) * B := by
  have hs (i : ι) := Real.sqrt_pos.mpr (hw i)
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (h 0 0)) (hw 0)
  constructor
  · refine le_trans (le_of_eq ?_) (entry_le_opNorm _ 0 0)
    rw [mul_diagonal, diagonal_mul, h₀, mul_right_comm, mul_inv_cancel₀ (hs 0).ne', one_mul]
  · apply opNorm_le_weighted _ w (fun i => (hw i).le) hB
    intro i j
    rw [mul_diagonal, diagonal_mul, abs_mul, abs_mul, abs_of_pos (hs i), abs_inv,
      abs_of_pos (hs j), ← div_eq_mul_inv, div_le_iff₀ (hs j)]
    refine (mul_le_mul_of_nonneg_left (h i j) (hs i).le).trans_eq ?_
    calc
      _ = Real.sqrt (w i) * (Real.sqrt (w j) ^ 2 * B) := by rw [Real.sq_sqrt (hw j).le]
      _ = _ := by ring

/-- Equation `eq:norm`, including the endpoint and the empty word. -/
theorem transfer_norm {z : ℝ} (hz : 2 ≤ z) (w : List Bool) :
    C z w ≤ ‖transfer z 1 w‖ ∧ ‖transfer z 1 w‖ ≤ 2 * C z w := by
  have h := weighted_norm (transfer z 1 w) (fun _ => 1) (B := C z w) (fun _ => one_pos)
    (fun i j => by simpa using transfer_entry_bound hz w i j) (transfer_zero_zero z 1 w)
  simpa [diagonal_one] using h

end JSR.Model
