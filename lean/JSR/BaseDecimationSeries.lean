import JSR.Tail
import JSR.HighCoeff
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars

/-! # Decimation of every Taylor coefficient

Compare the real deficit with the convergent substitution into the formal series
of the smaller period. The isolated zeros theorem identifies all coefficients,
although the real identity is available only to the right of zero.
-/

noncomputable section

namespace JSR.Gap

open Finset Filter Function FormalMultilinearSeries
open scoped Topology NNReal ENNReal

private theorem power_unique (b : ℕ → ℝ)
    (h : ∀ t : ℝ, 0 < t → t < 1 / 5 → HasSum (fun n => b n * t ^ n) 0) :
    b = 0 := by
  let p := ofScalars ℝ b
  have hp : 0 < p.radius := by
    let r : ℝ≥0 := 1 / 10
    have hr : 0 < (r : ℝ) := by norm_num [r]
    have hs := (h r hr (by norm_num [r])).summable.norm
    refine lt_of_lt_of_le (show (0 : ℝ≥0∞) < r by unfold r; positivity)
      (p.le_radius_of_summable_norm ?_)
    simpa only [p, ofScalars_norm, norm_mul, norm_pow, Real.norm_eq_abs,
      abs_of_pos hr] using hs
  have hs := (p.hasFPowerSeriesOnBall hp).hasFPowerSeriesAt
  have he : p = 0 := by
    by_contra hn
    have hi : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono _ fun x hx => ne_of_gt hx
    have hz : ∀ᶠ t : ℝ in 𝓝[>] 0, p.sum t = 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5))] with t ht ht'
      change ofScalarsSum b t = 0
      rw [ofScalars_sum_eq]
      exact (h t ht ht').tsum_eq
    exact hz.frequently ((hs.locally_ne_zero hn).filter_mono hi)
  funext n
  rw [← coeff_ofScalars (p := b), show ofScalars ℝ b = 0 from he]
  rfl

/-- Identify all coefficients using only the values of the real deficit on
the positive interval. This holds for any block, including an edge period. -/
theorem period_series_iff (x : ℤ → Bool) (p : ℕ) (a : ℕ → ℝ) :
    (∀ t : ℝ, 0 < t → t < 1 / 5 →
      HasSum (fun n => a n * t ^ n) (JSR.Path.D t x p)) ↔
    a = fun n => (S x p n : ℝ) := by
  have hs (t : ℝ) (ht : 0 < t) (ht' : t < 1 / 5) :
      HasSum (fun n => (S x p n : ℝ) * t ^ n) (JSR.Path.D t x p) := by
    simpa only [S, block, Rat.cast_sum, Finset.sum_mul, JSR.Path.D, JSR.Majorant.a]
      using hasSum_sum (fun i (_ : i ∈ range p) => hasSum_localSeries x i ht.le ht')
  refine ⟨fun ha => sub_eq_zero.mp (power_unique _ ?_), fun he => he.symm ▸ hs⟩
  intro t ht ht'
  simpa only [Pi.sub_apply, sub_mul, sub_self] using (ha t ht ht').sub (hs t ht ht')

open PowerSeries JSR.Majorant

private lemma hasSum_reduced (y : Seq) (i : ℤ) {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 5) :
    HasSum (fun n => a ((localSeries y i).subst (T X)) n * t ^ n) (Path.L (tau t) y i) := by
  have h₀ := (abs_of_nonneg ht.le).trans_lt ht'
  have h₁ := (tau_le_self ht.le).trans_lt ht'
  have hT : value t (T X) = tau t := by rw [value_T h₀ bound_X constantCoeff_X, value_X]
  have hT' := T_bound bound_X constantCoeff_X
  have h := localSeries_bound y i
  have hs := (h.subst hT' T_const).hasSum h₀
  rw [value_subst h₀ h hT' T_const (by
    rw [hT, abs_of_nonneg (tau_nonneg ht.le)]
    exact h₁), hT, value_localSeries y i (tau_nonneg ht.le) h₁] at hs
  exact hs

/-- An expansion can be translated by any integer before taking the period sum. -/
theorem decimation_coeff {x y : Seq} {s : Bool} {k : ℕ} {u : ℤ}
    (hx : Periodic x ((3 * k : ℕ) : ℤ)) (hy : Periodic y (k : ℤ))
    (he : Path.shift x u = Path.E s y) (n : ℕ) :
    S x (3 * k) n = block k (fun i => coeff n ((localSeries y i).subst (T X))) := by
  let b := fun m => block k (fun i => coeff m ((localSeries y i).subst (T X)))
  have hb : (fun m => (b m : ℝ)) = fun m => (S x (3*k) m : ℝ) := by
    apply (period_series_iff x (3*k) _).mp
    intro t ht ht'
    rw [← Path.D_shift hx t u, he, Path.decimation s hy ht.le ht'.le]
    simpa only [b, block, Rat.cast_sum, Finset.sum_mul, Path.D, a]
      using hasSum_sum (fun i (_ : i ∈ range k) => hasSum_reduced y i ht ht')
  exact_mod_cast (show (S x (3*k) n : ℝ) = (b n : ℝ) from congrFun hb.symm n)

/-- The cubic change of parameter starts in degree three. Its square has
leading terms of degrees six and seven with coefficients one and minus four. -/
theorem decimation_three_six_seven {x y : Seq} {s : Bool} {k : ℕ} {u : ℤ}
    (hx : Periodic x ((3 * k : ℕ) : ℤ)) (hy : Periodic y (k : ℤ))
    (he : Path.shift x u = Path.E s y) :
    S x (3*k) 3 = S y k 1 ∧
      S x (3*k) 6 = -4 * S y k 1 + S y k 2 ∧
      S x (3*k) 7 = 5 * S y k 1 - 4 * S y k 2 := by
  have h := decimation_coeff hx hy he
  rw [h 3, h 6, h 7]
  simp only [subst_T_three, subst_T_six, subst_T_seven, S, block, sum_add_distrib,
    sum_sub_distrib, mul_sum, and_self]

end JSR.Gap
