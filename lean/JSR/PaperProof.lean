import JSR.HighByInsertion
import JSR.MarkedInduction
import JSR.Classification
import JSR.Polynomial

/-! # From the insertion proof and the marked interval to OP-00163

These endpoints use the compression induction for the high coefficients
and close the interval between the outermost complete marks.
-/

open Function Finset
noncomputable section
namespace JSR.Paper

open JSR.Path

variable {p : ℕ} {x : ℤ → Bool} {t : ℝ}

theorem polynomial_bound (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1 / 2^35) : PolyEstimate t :=
  poly_estimate_of_short (fun _ _ hp hx =>
    classify_period hp hx (Gap.high_by_insertion hp (Gap.periodic_edges hx))) t ht ht'

theorem prop_path (hp : 0 < p) (hx : Periodic x (p : ℤ)) (ht : 0 < t)
    (ht' : t ≤ 1 / 2^35) : PeriodBound x p t :=
  period_bound_from_marks polynomial_bound tail_estimate p hp x hx t ht ht'

theorem strict (hp : 0 < p) (hx : Periodic x (p : ℤ)) (ht : 0 < t)
    (ht' : t ≤ 1 / 2^35) : 0 < D t x p :=
  (prop_path hp hx ht ht').1

theorem nonnegative : DeficitNonnegative :=
  fun _ ht ht' _ _ hp hx => (strict hp hx ht ht').le

theorem infimum (ht : 0 < t) (ht' : t ≤ 1 / 2^35) : sInf (averages t) = 0 :=
  averages_inf_of_nonneg ht.le (ht'.trans (by norm_num)) (nonnegative t ht ht')

theorem formula {c : ℕ} (hc : 0 < c) :
    jsr (asReal (evalPair Model.P c)) = phi (196418 * (c : ℝ)) ^ 27 :=
  Model.formula_of_nonnegative nonnegative hc

theorem path : PathTheorem := path_of_nonnegative nonnegative

theorem negative : ¬ AlgebraicityQuestion := negative_of_path path

end JSR.Paper
