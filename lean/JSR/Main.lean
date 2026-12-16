import JSR.Classification
import JSR.Polynomial
import JSR.HighCounts
import JSR.Closing

/-! # The path construction and the negative answer to OP-00163 -/

open Function Polynomial
noncomputable section
namespace JSR

namespace Gap

/-- The two high-order identities hold for every edge period, including
periods for which the signs are antiperiodic. -/
theorem high {x : Seq} {p : ℕ} (hp : 0 < p) (hx : Periodic (pair x 1) (p : ℤ))
    (h1 : S x p 1 = 0) (h2 : S x p 2 = 0) (h3 : S x p 3 = 0)
    (h4 : S x p 4 = 0) (h5 : S x p 5 = 0) :
    S x p 6 = 4 * (gapCount x p [2,4,2,4] + gapCount x p [4,2,4,2]) ∧
    S x p 7 + 4 * S x p 6 = 8 * gapCount x p [4,4] := by
  rw [S_six_R hx, S_seven_R hx]
  exact high_counts hp hx h1 h2 h3 h4 h5

end Gap

namespace Path

theorem poly_estimate (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1 / 2^35) : PolyEstimate t :=
  poly_estimate_of_short (fun _ _ hp hx =>
    classify_period hp hx (Gap.high hp (Gap.periodic_edges hx))) t ht ht'

variable {p : ℕ} {x : ℤ → Bool} {t : ℝ}

theorem prop_path (hp : 0 < p) (hx : Periodic x (p : ℤ)) (ht : 0 < t)
    (ht' : t ≤ 1 / 2^35) : PeriodBound x p t :=
  period_bound closing poly_estimate tail_estimate p hp x hx t ht ht'

theorem strict (hp : 0 < p) (hx : Periodic x (p : ℤ)) (ht : 0 < t)
    (ht' : t ≤ 1 / 2^35) : 0 < D t x p :=
  (prop_path hp hx ht ht').1

theorem quantitative (hp : 0 < p) (hx : Periodic x (p : ℤ)) (ht : 0 < t)
    (ht' : t ≤ 1 / 2^35) : 13/16 * delta x p * t^7 ≤ D t x p :=
  let h := prop_path hp hx ht ht'
  h.2.1.trans h.2.2

theorem infimum (ht : 0 < t) (ht' : t ≤ 1 / 2^35) : sInf (averages t) = 0 :=
  infimum_of_estimates closing poly_estimate tail_estimate ht ht'

theorem nonnegative : DeficitNonnegative :=
  nonnegative_of_estimates closing poly_estimate tail_estimate

end Path

theorem Model.formula {c : ℕ} (hc : 0 < c) :
    jsr (asReal (evalPair Model.P c)) = phi (196418 * (c : ℝ)) ^ 27 :=
  Model.formula_of_nonnegative Path.nonnegative hc

theorem path : PathTheorem := path_of_nonnegative Path.nonnegative

/-- Specialization to a pair of positive unimodular integer matrices. -/
theorem integer_pair :
    ∃ A : Bool → Mat 2239488 ℤ, (∀ s, StrictlyPositive (A s)) ∧
      (∀ s, (A s).det = 1) ∧ jsr (asReal A) = phi 196418 ^ 27 ∧
      Transcendental ℚ (jsr (asReal A)) :=
  integer_pair_of_path path

theorem counterexample : Counterexample := counterexample_of_path path

theorem negative : ¬ AlgebraicityQuestion := negative_of_path path

/-- The finite rational set at c = 1, with both formulations of transcendence. -/
theorem op00163 :
    ∃ (S : Finset (Mat 2239488 ℚ)) (h : S.Nonempty),
      rationalJSR S h = phi 196418 ^ 27 ∧ Transcendental ℚ (rationalJSR S h) ∧
      ∀ q : ℤ[X], q ≠ 0 → aeval (rationalJSR S h) q ≠ 0 := by
  obtain ⟨A, _, _, he, ht⟩ := integer_pair
  refine ⟨asRational A, asRational_nonempty A, ?_⟩
  rw [rationalJSR_asRational]
  exact ⟨he, ht, fun q hq h => (transcendental_iff_no_int_root _).mp ht ⟨q, hq, h⟩⟩

end JSR
