import JSR.Boundary

/-!
# Periodic approximations

Iterated expansion of a one-letter word gives periods with uniformly bounded
total deficit, hence average deficit tending to zero.
-/

noncomputable section
namespace JSR.Path

open Filter Function Topology

variable {t : ℝ}

/-- Two-sided sign sequence after `n` successive expansions. -/
def tower (n : ℕ) := (E true)^[n] (fun _ => true)

theorem periodic_tower (n : ℕ) : Periodic (tower n) ((3 ^ n : ℕ) : ℤ) := by
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    rw [pow_succ', tower, iterate_succ_apply']
    exact periodic_E true ih

theorem D_tower (ht : 0 ≤ t) (ht' : t ≤ 1 / 5) (n : ℕ) :
    D t (tower n) (3 ^ n) = D (tau^[n] t) (tower 0) 1 := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [show tower (n + 1) = E true (tower n) from iterate_succ_apply' ..,
      pow_succ', decimation true (periodic_tower n) ht ht', iterate_succ_apply]
    exact ih (tau_nonneg ht) ((tau_le_self ht).trans ht')

theorem abs_L_le (ht : 0 ≤ t) (ht' : t ≤ 1 / 5) (x : ℤ → Bool) (i : ℤ) :
    |L t x i| ≤ 13 := by
  have h (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1 / 5) (j : ℤ) :
      |K u - g u x j i| ≤ 11 / 10 := by
    have h₁ := abs_g_le x j i ((abs_of_nonneg hu).trans_le hu')
    have h₂ := Real.log_le_sub_one_of_pos (show 0 < 1 + u by positivity)
    rw [abs_le] at h₁ ⊢
    constructor <;> linarith [K_le hu, K_nonneg hu]
  have h' := h (tau t) (tau_nonneg ht) ((tau_le_self ht).trans ht')
  rw [L, abs_le]
  constructor <;> linarith [(abs_le.mp (h t ht ht' 1)), (abs_le.mp (h t ht ht' 2)),
    abs_le.mp (h' 1), abs_le.mp (h' 5), abs_le.mp (h' 7)]

theorem abs_D_tower (ht : 0 ≤ t) (ht' : t ≤ 1 / 5) (n : ℕ) :
    |D t (tower n) (3 ^ n)| ≤ 13 := by
  rw [D_tower ht ht']
  have h := tau_iterate_bounds ht n
  simpa [D] using abs_L_le h.1 (h.2.trans ht') (tower 0) 0

theorem tendsto_tower (ht : 0 ≤ t) (ht' : t ≤ 1 / 5) :
    Tendsto (fun n : ℕ => D t (tower n) (3 ^ n) / (3 : ℝ) ^ n) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a := fun n : ℕ => 13 / (3 : ℝ) ^ n)
  · intro n
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (3 : ℝ) ^ n)]
    exact div_le_div_of_nonneg_right (abs_D_tower ht ht' n) (by positivity)
  · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

def averages (t : ℝ) : Set ℝ :=
  {a | ∃ (x : ℤ → Bool) (p : ℕ), 0 < p ∧ Periodic x (p : ℤ) ∧ a = D t x p / p}

theorem tower_mem_averages (t : ℝ) (n : ℕ) :
    D t (tower n) (3 ^ n) / (3 : ℝ) ^ n ∈ averages t :=
  ⟨tower n, 3 ^ n, by positivity, periodic_tower n, by push_cast; rfl⟩

/-- The remaining input for the infimum assertion is nonnegativity on all periods. -/
theorem averages_isGLB_of_nonneg (ht : 0 ≤ t) (ht' : t ≤ 1 / 5)
    (h : ∀ (x : ℤ → Bool) (p : ℕ), 0 < p → Periodic x (p : ℤ) → 0 ≤ D t x p) :
    IsGLB (averages t) 0 := by
  constructor
  · rintro _ ⟨x, p, hp, hx, rfl⟩
    exact div_nonneg (h x p hp hx) (by positivity)
  · intro b hb
    exact ge_of_tendsto (tendsto_tower ht ht')
      (Eventually.of_forall fun n => hb (tower_mem_averages t n))

theorem averages_inf_of_nonneg (ht : 0 ≤ t) (ht' : t ≤ 1 / 5)
    (h : ∀ (x : ℤ → Bool) (p : ℕ), 0 < p → Periodic x (p : ℤ) → 0 ≤ D t x p) :
    sInf (averages t) = 0 :=
  (averages_isGLB_of_nonneg ht ht' h).csInf_eq ⟨_, tower_mem_averages t 0⟩

end JSR.Path
