import JSR.Periods
import JSR.Radius

/-!
# From bounded path distortion to the joint spectral radius

For the upper bound, periodically extend a maximizing finite word. For the
lower bound, use the periods obtained by expanding one letter. Both bounds
apply at every length `3 ^ n`, a cofinal subsequence of the norm limit.
-/

noncomputable section

namespace JSR.Path

open Function Filter Topology
open scoped Matrix.Norms.L2Operator

theorem periodic_extension (w : List Bool) :
    ∃ x : ℤ → Bool, Periodic x (w.length : ℤ) ∧ segment x 0 w.length = w := by
  let x := fun i : ℤ => w[(i % (w.length : ℤ)).toNat]?.getD false
  refine ⟨x, ?_, ?_⟩
  · intro i
    simp [x]
  · apply List.ext_getElem
    · simp
    intro i _ hi
    have h : (i : ℤ) % w.length = i := Int.emod_eq_of_lt (by omega) (by omega)
    simp only [segment, List.getElem_map, List.getElem_range]
    simp [x, h, hi]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {z : ℝ} {A : Bool → Matrix ι ι ℝ}

/-- A single distortion constant works for all word lengths. -/
def Realizes (z : ℝ) (A : Bool → Matrix ι ι ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ w, B z w ≤ c * ‖wordProd A w‖ ∧ ‖wordProd A w‖ ≤ c * B z w

theorem log_maxNorm_bound (hz : 0 < z) (ht : 1 / z ^ 2 ≤ 1 / 5)
    {c : ℝ} (hc : 0 < c)
    (hA : ∀ w, B z w ≤ c * ‖wordProd A w‖ ∧ ‖wordProd A w‖ ≤ c * B z w)
    (hD : ∀ (x : ℤ → Bool) (p : ℕ), 0 < p → Periodic x (p : ℤ) → 0 ≤ D (1 / z ^ 2) x p)
    (n : ℕ) :
    0 < maxNorm A (3 ^ n) ∧
      |Real.log (maxNorm A (3 ^ n)) - (3 : ℝ) ^ n * (27 * Real.log (phi z))| ≤
        Real.log c + 65 := by
  let v := segment (tower n) 0 (3 ^ n)
  have h₁ : B z v ≤ c * maxNorm A (3 ^ n) := by
    have h := le_maxNorm A v
    rw [show v.length = 3 ^ n from segment_length ..] at h
    exact (hA v).1.trans (mul_le_mul_of_nonneg_left h hc.le)
  have hp : 0 < maxNorm A (3 ^ n) :=
    pos_of_mul_pos_right ((B_pos hz ht v).trans_le h₁) hc.le
  obtain ⟨w, hw, he⟩ := maxNorm_attained A (3 ^ n)
  obtain ⟨x, hx, hxw⟩ := periodic_extension w
  rw [hw] at hx hxw
  have h₂ : maxNorm A (3 ^ n) ≤ c * B z w := he.trans_le (hA w).2
  have hl := Real.log_le_log (B_pos hz ht v) h₁
  have hu := Real.log_le_log hp h₂
  rw [Real.log_mul hc.ne' hp.ne'] at hl
  rw [Real.log_mul hc.ne' (B_pos hz ht w).ne'] at hu
  have hv := abs_le.mp (total_period (tower n) hz ht (3 ^ n))
  have hw' := abs_le.mp (total_period x hz ht (3 ^ n))
  rw [hxw] at hw'
  push_cast at hw' hv
  refine ⟨hp, abs_le.mpr ⟨?_, ?_⟩⟩
  · change Real.log (B z (segment (tower n) 0 (3 ^ n))) ≤ _ at hl
    linarith only [hl, hv, abs_le.mp (abs_D_tower (by positivity) ht n)]
  · linarith only [hu, hw', hD x (3 ^ n) (by positivity) hx]

/-- The path estimate required here is only nonnegativity of the total deficit. -/
theorem jsr_eq_of_realizes (hz : 0 < z) (ht : 1 / z ^ 2 ≤ 1 / 5)
    (hA : Realizes z A)
    (hD : ∀ (x : ℤ → Bool) (p : ℕ), 0 < p → Periodic x (p : ℤ) → 0 ≤ D (1 / z ^ 2) x p) :
    jsr A = phi z ^ 27 := by
  obtain ⟨c, hc, h⟩ := hA
  have hb := log_maxNorm_bound hz ht hc h hD
  have hlog : Tendsto (fun n : ℕ => Real.log (maxNorm A (3 ^ n)) * (1 / (3 : ℝ) ^ n))
      atTop (𝓝 (27 * Real.log (phi z))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _)
      (g := fun n : ℕ => (Real.log c + 65) / (3 : ℝ) ^ n)
    · intro n
      rw [Real.norm_eq_abs, show Real.log (maxNorm A (3 ^ n)) * (1 / (3 : ℝ) ^ n) -
          27 * Real.log (phi z) =
          (Real.log (maxNorm A (3 ^ n)) - (3 : ℝ) ^ n * (27 * Real.log (phi z))) /
            (3 : ℝ) ^ n by field_simp, abs_div, abs_of_pos (by positivity : 0 < (3 : ℝ) ^ n)]
      exact div_le_div_of_nonneg_right (hb n).2 (by positivity)
    · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hs := (tendsto_jsr A).comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 3))
  have he := hlog.rexp
  rw [show (27 : ℝ) * Real.log (phi z) = Real.log (phi z ^ 27) by
      rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos (phi_pos hz) _)] at he
  apply tendsto_nhds_unique hs (he.congr ?_)
  intro n
  simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_def_of_pos (hb n).1]

end JSR.Path
