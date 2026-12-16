import JSR.Taylor

/-! # Dependence of formal coefficients on the last signs -/

open Finset PowerSeries

namespace JSR.Gap

variable {x y : Seq} {i j : ℤ}

theorem ratio_agrees (s : ℤ) (n : ℕ)
    (h : ∀ a : ℕ, a ≤ n → x (i - a * s) = y (j - a * s)) :
    ratio x s n i = ratio y s n j := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    have hp : pair x s (i - s) = pair y s (j - s) := by
      have h0 := h 0 (by omega)
      have h1 := h 1 (by omega)
      simp only [Nat.cast_zero, Nat.cast_one, one_mul, zero_mul, sub_zero] at h0 h1
      simp only [pair, sub_add_cancel, h0, h1]
    rw [ratio, ratio, hp, ih (i := i - s) (j := j - s)]
    intro a ha
    have h' := h (a + 1) (by omega)
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, sub_sub, add_comm s] using h'

theorem coeff_g_local (s n m : ℕ) (hsm : n * s ≤ m)
    (h : ∀ a : ℕ, a ≤ m → x (i - a) = y (j - a)) :
    coeff n (g x s i) = coeff n (g y s j) := by
  have hr : ratio x s n i = ratio y s n j := by
    apply ratio_agrees
    intro a ha
    simpa only [Nat.cast_mul] using h (a * s) ((Nat.mul_le_mul_right s ha).trans hsm)
  rw [g, g, coeff_mk, coeff_mk, hr]

theorem coeff_localSeries_local (n : ℕ)
    (h : ∀ a : ℕ, a ≤ max (2 * n) (7 * (n / 3)) → x (i - a) = y (j - a)) :
    coeff n (localSeries x i) = coeff n (localSeries y j) := by
  have h₁ := coeff_g_local 1 n _ (by omega) h
  have h₂ := coeff_g_local 2 n _ (by omega) h
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at h₁ h₂
  simp only [localSeries, map_add, map_sub, two_mul, h₁, h₂, coeff_subst_range T_const]
  rw [add_right_inj]
  apply sum_congr rfl
  intro d _
  by_cases hd : 3 * d ≤ n
  · have hd' : d ≤ n / 3 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    have h₁' := coeff_g_local 1 d _ (by omega) h
    have h₅' := coeff_g_local 5 d _ (by omega) h
    have h₇' := coeff_g_local 7 d _ (by omega) h
    norm_num only [Nat.cast_one, Nat.cast_ofNat] at h₁' h₅' h₇'
    have hf : (5 : PowerSeries ℚ) = 2 + 2 + 1 := by norm_num
    simp only [hf, add_mul, one_mul, two_mul, map_add, map_sub, h₁', h₅', h₇']
  · simp only [T, mul_pow, ← pow_mul, coeff_X_pow_mul', ite_eq_right hd, mul_zero]

end JSR.Gap

namespace JSR.Path

theorem poly_local (t : ℝ) (x : ℤ → Bool) (i : ℤ) (y : ℤ → Bool) (j : ℤ)
    (h : ∀ a : ℕ, a ≤ 14 → x (i - a) = y (j - a)) : poly t x i = poly t y j := by
  unfold poly
  apply sum_congr rfl
  intro n hn
  have hn' := (mem_Icc.mp hn).2
  rw [Gap.coeff_localSeries_local (x := x) (i := i) (y := y) (j := j) n
    (fun a ha => h a (by omega))]

end JSR.Path
