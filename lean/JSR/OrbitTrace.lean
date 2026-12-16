import JSR.AnalyticPaths
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Formal quotients and the eigenvalue of a closed orbit

The stabilized path quotients satisfy the exact transfer equation in
rational power series. Closing an orbit therefore identifies a root of the
characteristic polynomial with constant term one. The logarithm of this
root is the sum of the original logarithmic increments on that orbit.
-/

noncomputable section
namespace JSR.Gap.Orbit

open PowerSeries Function Finset Matrix

abbrev Series := PowerSeries ℚ

private lemma log_derivative {f : Series} (hf : constantCoeff f = 1) :
    d⁄dX (logOf f) * f = d⁄dX f := by
  have hs := HasSubst.of_constantCoeff_zero' (show constantCoeff (f - 1) = 0 by simp [hf])
  have he := congrArg (substAlgHom hs) (derivative_log_mul_one_add_X (A := ℚ))
  rw [map_mul, map_add, map_one, substAlgHom_X, coe_substAlgHom, add_sub_cancel] at he
  rw [logOf_eq, derivative_subst hs, map_sub, derivative_one, sub_zero, mul_right_comm,
    he, one_mul]

lemma log_mul {f g : Series} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    logOf (f * g) = logOf f + logOf g := by
  have hfg : constantCoeff (f * g) = 1 := by simp [hf, hg]
  refine derivative.ext ?_ ?_
  · have hn : f * g ≠ 0 := by
      intro hz
      simp [hz] at hfg
    apply mul_right_cancel₀ hn
    rw [log_derivative hfg, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [add_mul, ← mul_assoc, log_derivative hf, mul_comm f g, ← mul_assoc, log_derivative hg]
    ring
  · simp [constantCoeff_logOf hfg, constantCoeff_logOf hf, constantCoeff_logOf hg]

variable (x : Seq) (j i : ℤ)

/-- The stabilized ratio, regarded as a single power series. -/
def xi : Series := mk fun n => coeff n (ratio x j n i)

lemma xi_const : constantCoeff (xi x j i) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, xi, coeff_mk, coeff_zero_eq_constantCoeff_apply,
    ratio_const]

lemma xi_agree (n : ℕ) : X ^ (n+1) ∣ xi x j i - ratio x j n i := by
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, xi, coeff_mk, sub_eq_zero]
  have he := X_pow_dvd_iff.mp (ratio_stable x j i m n (by omega)) m (by omega)
  rw [map_sub, sub_eq_zero] at he
  exact he.symm

lemma log_xi : logOf (xi x j i) = g x j i := by
  ext n
  rw [g, coeff_mk]
  exact coeff_log_congr (xi_const ..) (ratio_const ..) (xi_agree ..)

lemma xi_periodic {p : ℕ} (hx : Periodic (pair x 1) (p : ℤ)) :
    Periodic (xi x j) (p : ℤ) := by
  intro a
  simp only [xi, periodic_ratio hx j _ a]

theorem xi_next :
    xi x j (i + j) = 1 - X * (C (pair x j i) * (xi x j i)⁻¹) := by
  ext n
  cases n with
  | zero => simp only [coeff_zero_eq_constantCoeff_apply, xi_const, map_sub, map_one, map_mul,
      constantCoeff_X, zero_mul, sub_zero]
  | succ n =>
    have h := inv_congr_dvd (xi_const x j i) (ratio_const x j n i) (xi_agree x j i n)
    have he := X_pow_dvd_iff.mp h n (by omega)
    rw [map_sub, sub_eq_zero] at he
    rw [xi, coeff_mk, ratio, add_sub_cancel_right, map_sub, map_sub,
      coeff_succ_X_mul, coeff_succ_X_mul, coeff_C_mul, coeff_C_mul, ← he]

abbrev Two (R : Type*) := Matrix (Fin 2) (Fin 2) R

/-- Products with the last transfer matrix on the left. -/
def transfer {R : Type*} [CommRing R] (t : R) : ℕ → Two R
  | 0 => 1
  | n+1 =>
    let a := i + (n : ℤ) * j
    !![1, -t * (sign R (x a) * sign R (x (a+j))); 1, 0] * transfer t n

/-- Eigenvalue candidate along the first n steps. -/
def eigen (n : ℕ) := ∏ m ∈ range n, xi x j (i + (m : ℤ) * j)

lemma eigen_const (n : ℕ) : constantCoeff (eigen x j i n) = 1 := by
  simp [eigen, map_prod, xi_const]

theorem log_eigen (n : ℕ) :
    logOf (eigen x j i n) = ∑ m ∈ range n, g x j (i + (m : ℤ) * j) := by
  induction n with
  | zero => simp [eigen, logOf_eq]
  | succ n ih =>
    rw [eigen, prod_range_succ, ← eigen, log_mul (eigen_const ..) (xi_const ..),
      ih, log_xi, sum_range_succ]

private lemma C_pair (a : ℤ) :
    C (pair x j a) = sign Series (x a) * sign Series (x (a+j)) := by
  cases ha : x a <;> cases hb : x (a+j) <;> simp [pair, ha, hb]

private lemma xi_action (a : ℤ) : xi x j a * xi x j (a+j) =
    xi x j a - X * (sign Series (x a) * sign Series (x (a+j))) := by
  rw [xi_next, C_pair, mul_sub, mul_one, ← mul_assoc X, mul_comm (xi x j a) (_ * _),
    mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [xi_const]), mul_one]

theorem transfer_action (n : ℕ) :
    let M := transfer x j i (X : Series) n
    M 0 0 * xi x j i + M 0 1 = eigen x j i n * xi x j (i + (n : ℤ)*j) ∧
    M 1 0 * xi x j i + M 1 1 = eigen x j i n := by
  induction n with
  | zero => simp [transfer, eigen]
  | succ n ih =>
    dsimp only at ih ⊢
    have he : eigen x j i (n+1) = eigen x j i n * xi x j (i + (n : ℤ)*j) :=
      prod_range_succ _ _
    rw [he, Nat.cast_succ, add_mul, one_mul, ← add_assoc, mul_assoc (eigen x j i n), xi_action]
    simp only [transfer, Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.of_apply, one_mul, zero_mul, add_zero]
    constructor
    · linear_combination ih.1 - X * (sign Series (x (i + ↑n * j)) *
        sign Series (x (i + ↑n * j + j))) * ih.2
    · exact ih.1

/-- The characteristic equation on an orbit closing at distance p. -/
theorem characteristic {p : ℕ} (hx : Periodic (pair x 1) (p : ℤ)) (n : ℕ)
    (hn : (n : ℤ) * j = p) :
    let M := transfer x j i (X : Series) n
    let z := eigen x j i n
    z ^ 2 - M.trace * z + M.det = 0 := by
  obtain ⟨ha, hb⟩ := transfer_action x j i n
  rw [hn, xi_periodic x j hx i] at ha
  dsimp only
  rw [trace_fin_two, det_fin_two]
  let M := transfer x j i (X : Series) n
  linear_combination - M 1 0 * ha + (M 0 0 - eigen x j i n) * hb

end JSR.Gap.Orbit
