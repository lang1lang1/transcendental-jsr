import JSR.MultiHeight
import JSR.MultiHeightMinimal

/-!
# Integer parameters and a single algebraic rate

A nontrivial product relation supplies an integral dependence of real
logarithms. One extra algebraic number suffices, using the reciprocal when
the product is less than one.
-/

noncomputable section
open Filter Asymptotics Finset Function NumberField IntermediateField
open scoped Classical
namespace JSR.Multi

def diagonal (e m : ℕ) : ℚ := if m = e then 1 else 0

theorem geometric_jet {u : ℝ} (hu : 1 < u) :
    Jet (Real.log u) (fun n => (u : ℂ)⁻¹ ^ (3 ^ n : ℕ)) diagonal := by
  refine ⟨fun e m hm => by simp [diagonal, hm.ne], fun e => by simp [diagonal], ?_⟩
  intro e N
  refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
  have hp : 0 < u := by linarith
  have hs : (scale (Real.log u) n : ℂ) = (u : ℂ)⁻¹ ^ (3 ^ n : ℕ) := by
    simp [scale, Real.exp_neg, Real.exp_log hp]
  have he : scale (Real.log u * N) n = scale (Real.log u) n ^ N := by
    rw [scale, scale, ← neg_mul, mul_comm, Real.exp_nat_mul, ← pow_mul, Nat.mul_comm, pow_mul]
  simp only [diagonal, apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_one, Rat.cast_zero, ite_mul, one_mul, zero_mul,
    sum_ite_eq', mem_range, ← hs, he]
  by_cases h : e < N
  · simp [h]
  · simp only [h, ↓reduceIte, sub_zero, norm_pow, Complex.norm_real]
    have ht : ‖scale (Real.log u) n‖ ≤ 1 := by
      rw [scale, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by
        linarith [Real.log_pos hu]))
    exact pow_le_pow_of_le_one (norm_nonneg _) ht (le_of_not_gt h)

theorem log_aux {v : ℝ} (hv : 0 < v) (halg : IsAlgebraic ℚ v) :
    ∃ ω : ℝ, 1 < ω ∧ IsAlgebraic ℚ ω ∧ ∃ k : ℤ, Real.log ω * k + Real.log v = 0 := by
  rcases lt_trichotomy v 1 with h | h | h
  · exact ⟨v⁻¹, one_lt_inv₀ hv |>.mpr h, halg.inv, 1, by simp [Real.log_inv]⟩
  · exact ⟨2, by norm_num, by exact_mod_cast (isAlgebraic_natCast 2), 0, by simp [h]⟩
  · exact ⟨v, h, halg, -1, by simp⟩

variable {I : Type} {c : I → ℕ} {ω : ℝ}

def base (c : I → ℕ) (ω : ℝ) : Option I → ℝ
  | none => ω
  | some i => phi (196418 * (c i : ℝ))

def rate (c : I → ℕ) (ω : ℝ) (i : Option I) : ℝ := Real.log (base c ω i)

def point (c : I → ℕ) (ω : ℝ) : Option I → ℕ → ℂ
  | none, n => (ω : ℂ)⁻¹ ^ (3 ^ n : ℕ)
  | some i, n => 1 / (196418 * (Relations.T^[n] (c i) : ℂ))

def coefficient (e : I → ℤ) (k : ℤ) : Option I → ℤ
  | none => k
  | some i => 27 * e i

theorem base_gt (hc : ∀ i, 0 < c i) (hω : 1 < ω) (i : Option I) : 1 < base c ω i := by
  cases i with
  | none => exact hω
  | some i => exact one_lt_phi (by have := hc i; positivity)

theorem rate_pos (hc : ∀ i, 0 < c i) (hω : 1 < ω) (i : Option I) : 0 < rate c ω i :=
  Real.log_pos (base_gt hc hω i)

lemma power_equal {a b : ℝ} (ha : 1 < a) (hb : 1 < b) {m n : ℤ}
    (h : Real.log a * m + Real.log b * n = 0) : a ^ m.natAbs = b ^ n.natAbs := by
  have hh := congrArg abs (eq_neg_of_add_eq_zero_left h)
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos (Real.log_pos ha), abs_of_pos (Real.log_pos hb)] at hh
  have hp : 0 < a := by linarith
  have hq : 0 < b := by linarith
  apply Real.log_injOn_pos (pow_pos hp _) (pow_pos hq _)
  rw [Real.log_pow, Real.log_pow, mul_comm, mul_comm _ (Real.log b)]
  simpa using hh

theorem rate_incommensurable (hs : Relations.PairSeparation)
    (hc : ∀ i, 0 < c i) (hsep : Relations.Separate c)
    (hω : 1 < ω) (ha : IsAlgebraic ℚ ω) : Incommensurable (rate c ω) := by
  intro i j hij m n hm hn he
  have hp := power_equal (base_gt hc hω i) (base_gt hc hω j) he
  have hm' : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have hn' : 0 < n.natAbs := Int.natAbs_pos.mpr hn
  have ht (i : I) : Transcendental ℚ (base c ω (some i)) := by
    intro halg
    exact target_transcendental (hc i) (halg.pow 27)
  cases i with
  | none =>
    cases j with
    | none => exact hij rfl
    | some j =>
      apply (ht j).pow hn'
      rw [← hp]
      exact ha.pow _
  | some i =>
    cases j with
    | none =>
      apply (ht i).pow hm'
      rw [hp]
      exact ha.pow _
    | some j =>
      apply hsep (show i ≠ j from fun h => hij (congrArg some h))
      apply hs _ _ _ _ (hc i) (hc j) hm' hn'
      change (base c ω (some i) ^ 27) ^ m.natAbs = (base c ω (some j) ^ 27) ^ n.natAbs
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 27, Nat.mul_comm 27, pow_mul, pow_mul, hp]

variable [Fintype I]

theorem rate_relation (hc : ∀ i, 0 < c i) (e : I → ℤ) (k : ℤ)
    (h : Real.log ω * k + Real.log (Relations.product c e) = 0) :
    weight (rate c ω) (coefficient e k) = 0 := by
  have hn : ∀ i ∈ univ, targetValue (c i) ^ e i ≠ 0 :=
    fun i _ => zpow_ne_zero _ (Relations.target_pos (hc i)).ne'
  rw [Relations.product, Real.log_prod hn] at h
  rw [weight, Fintype.sum_option]
  apply Eq.trans _ h
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [rate, base, coefficient, Real.log_zpow, targetValue, Real.log_pow]
  push_cast
  ring

end JSR.Multi
