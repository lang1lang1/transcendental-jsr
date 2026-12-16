import JSR.RationalJets
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Integral auxiliary polynomials

The coefficients of bidegree at most `D` are indexed by the square of
`Fin (D + 1)`. Requiring the first `D ^ 2 + 2 * D` coefficients to vanish
leaves at least one free variable over the rationals.
-/

noncomputable section
open Polynomial Filter Topology
open scoped Polynomial.Bivariate

namespace JSR.Boettcher

theorem exists_integral_kernel {ι : Type*} [Fintype ι] {N : ℕ} (h : N < Fintype.card ι)
    (A : Matrix (Fin N) ι ℚ) :
    ∃ a : ι → ℤ, a ≠ 0 ∧ A.mulVec (fun i => (a i : ℚ)) = 0 := by
  have hd : Module.finrank ℚ (Fin N → ℚ) < Module.finrank ℚ (ι → ℚ) := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h
  obtain ⟨v, hv, hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A.mulVecLin) hd)
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
  have hb' : ∀ i, ∃ a : ℤ, (a : ℚ) = (b : ℤ) • v i := fun i => hb i
  choose a ha using hb'
  have he : (fun i => (a i : ℚ)) = (b : ℤ) • v := funext ha
  refine ⟨a, ?_, by rw [he, Matrix.mulVec_smul, hv, smul_zero]⟩
  intro hz
  apply hv'
  funext i
  have hbi : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero b.property
  have h0 := ha i
  rw [hz, Pi.zero_apply, Int.cast_zero, zsmul_eq_mul] at h0
  exact (mul_eq_zero.mp h0.symm).resolve_left hbi

theorem exists_cancel_coeffs {ι : Type*} [Fintype ι] {N : ℕ} (h : N < Fintype.card ι)
    (p : ι → ℚ[X]) :
    ∃ a : ι → ℤ, a ≠ 0 ∧ X ^ N ∣ ∑ i, C (a i : ℚ) * p i := by
  let A : Matrix (Fin N) ι ℚ := Matrix.of fun n i => (p i).coeff n.val
  obtain ⟨a, ha, hA⟩ := exists_integral_kernel h A
  refine ⟨a, ha, X_pow_dvd_iff.mpr ?_⟩
  intro n hn
  have he := congrFun hA ⟨n, hn⟩
  simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at he
  rw [finsetSum_coeff]
  simp only [coeff_C_mul]
  simpa only [mul_comm] using he

abbrev Box (D : ℕ) := Fin (D + 1) × Fin (D + 1)

variable {D : ℕ}

/-- Evaluation of the integral auxiliary polynomial. -/
def aux (a : Box D → ℤ) (u y : ℂ) : ℂ :=
  ∑ i, (a i : ℂ) * u ^ i.1.val * y ^ i.2.val

theorem analyticAt_aux (a : Box D → ℤ) : AnalyticAt ℂ (fun u => aux a u (G u)) 0 :=
  Finset.analyticAt_fun_sum _ fun _ _ =>
    (analyticAt_const.fun_mul (analyticAt_id.fun_pow _)).fun_mul (analytic_G.fun_pow _)

theorem aux_sub (a : Box D → ℤ) (p : ℚ[X]) :
    ∃ h, AnalyticAt ℂ h 0 ∧ ∀ u, aux a u (G u) - aux a u (ev p u) =
      h u * (G u - ev p u) := by
  refine ⟨fun u => ∑ i, (a i : ℂ) * u ^ i.1.val * dividedPower G (ev p) i.2.val u,
    Finset.analyticAt_fun_sum _ fun _ _ =>
      (analyticAt_const.fun_mul (analyticAt_id.fun_pow _)).fun_mul
        (analyticAt_dividedPower analytic_G (analyticAt_ev p) _), ?_⟩
  intro u
  rw [aux, aux, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_sub, mul_assoc _ (dividedPower _ _ _ _), dividedPower_mul]

theorem exists_auxiliary (D : ℕ) :
    ∃ a : Box D → ℤ, a ≠ 0 ∧ ∃ r, AnalyticAt ℂ r 0 ∧
      ∀ᶠ u in 𝓝 (0 : ℂ), aux a u (G u) = u ^ (D ^ 2 + 2 * D) * r u := by
  let N := D ^ 2 + 2 * D
  obtain ⟨p, _, r, hr, he⟩ := exists_rational_jet N
  have h : N < Fintype.card (Box D) := by
    simp only [Box, Fintype.card_prod, Fintype.card_fin, N]
    nlinarith
  obtain ⟨a, ha, q, hq⟩ :=
    exists_cancel_coeffs h (fun i => X ^ i.1.val * p ^ i.2.val)
  have hev (u : ℂ) : aux a u (ev p u) = u ^ N * ev q u := by
    have h' := congrArg (fun p' => ev p' u) hq
    have hcast (z : ℤ) : Rat.castHom ℂ (z : ℚ) = (z : ℂ) := map_intCast _ _
    simpa only [aux, ev, eval₂_finsetSum, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
      hcast, mul_assoc] using h'
  obtain ⟨b, hb, hb'⟩ := aux_sub a p
  refine ⟨a, ha, fun u => ev q u + b u * r u,
    (analyticAt_ev q).fun_add (hb.fun_mul hr), ?_⟩
  filter_upwards [he] with u hu
  have he' := hb' u
  rw [hu, hev] at he'
  change aux a u (G u) = u ^ N * _
  linear_combination he'

/-- Clearing denominators in `x^(2D) Q(1/x, y/x)`. -/
def reversedAux (a : Box D → ℤ) : ℂ[X][Y] :=
  ∑ i, C (C (a i : ℂ) * X ^ (2 * D - i.1.val - i.2.val)) * Y ^ i.2.val

theorem coeff_reversedAux (a : Box D → ℤ) (i : Box D) :
    ((reversedAux a).coeff i.2.val).coeff (2 * D - i.1.val - i.2.val) = (a i : ℂ) := by
  rw [reversedAux, finsetSum_coeff, finsetSum_coeff, Finset.sum_eq_single i]
  · simp only [coeff_C_mul_X_pow, ↓reduceIte]
  · intro j _ hji
    rw [coeff_C_mul_X_pow]
    split_ifs with h
    · rw [coeff_C_mul_X_pow, ite_eq_right]
      intro he
      exact hji (Prod.ext (Fin.ext (by omega)) (Fin.ext h.symm))
    · exact coeff_zero _
  · simp

theorem reversedAux_ne_zero {a : Box D → ℤ} (ha : a ≠ 0) : reversedAux a ≠ 0 := by
  intro he
  apply ha
  funext i
  have h := coeff_reversedAux a i
  rw [he, coeff_zero, coeff_zero] at h
  exact_mod_cast h.symm

theorem eval_reversedAux (a : Box D → ℤ) {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    (reversedAux a).evalEval x y = x ^ (2 * D) * aux a (1 / x) (1 / x * y) := by
  rw [reversedAux, evalEval_finsetSum, aux, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [evalEval_mul, evalEval_C, eval_mul, eval_C, eval_pow, eval_X, evalEval_pow,
    evalEval_X, mul_pow, div_pow, one_pow]
  have h : x ^ (2 * D) = x ^ (2 * D - i.1.val - i.2.val) * x ^ i.1.val * x ^ i.2.val := by
    rw [← pow_add, ← pow_add, show 2 * D - i.1.val - i.2.val + i.1.val + i.2.val = 2 * D by omega]
  rw [h]
  field_simp

theorem tendsto_reciprocal :
    Tendsto (fun x : ℝ => 1 / (x : ℂ)) atTop (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by
      simp only [one_div]
      exact (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).inv_tendsto_atTop
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp h
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact one_div_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')

theorem aux_ne_zero {a : Box D → ℤ} (ha : a ≠ 0) :
    ∀ᶠ u in 𝓝[≠] (0 : ℂ), aux a u (G u) ≠ 0 := by
  refine (analyticAt_aux a).eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro h
  apply (reversedAux_ne_zero ha)
  apply phi_transcendental_function
  have ht := tendsto_nhdsWithin_iff.mp tendsto_reciprocal |>.1
  filter_upwards [ht.eventually h, eventually_gt_atTop (0 : ℝ)] with x h' hx
  have hx' := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [eval_reversedAux a hx']
  rw [G_eq (one_div_ne_zero hx'), one_div_one_div, phi_ofReal] at h'
  rw [h', mul_zero]

/-- The upper bound in multiplicative form. The constant is independent
of the real starting value and the iterate. -/
theorem exists_aux_upper (D : ℕ) :
    ∃ a : Box D → ℤ, a ≠ 0 ∧ ∃ B : ℝ, 0 < B ∧
      ∀ᶠ x : ℝ in atTop, let u := 1 / (x : ℂ)
                          let β := aux a u (u * (JSR.phi x : ℂ))
                          β ≠ 0 ∧ ‖β‖ * JSR.phi x ^ (D ^ 2 + 2 * D) ≤ B := by
  obtain ⟨a, ha, r, hr, he⟩ := exists_auxiliary D
  let N := D ^ 2 + 2 * D
  refine ⟨a, ha, (‖r 0‖ + 1) * 2 ^ N, by positivity, ?_⟩
  have ht := tendsto_nhdsWithin_iff.mp tendsto_reciprocal |>.1
  have hlim := (hr.continuousAt.tendsto.comp ht).norm
  have hb := hlim.eventually (gt_mem_nhds (show ‖r 0‖ < ‖r 0‖ + 1 by linarith))
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually he,
    tendsto_reciprocal.eventually (aux_ne_zero ha), hb,
    JSR.tendsto_phi_div.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))]
    with x hx hjet hne hbound hphi
  dsimp only
  have hG : G (1 / (x : ℂ)) = 1 / (x : ℂ) * (JSR.phi x : ℂ) := by
    rw [G_eq (one_div_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')), one_div_one_div, phi_ofReal]
  rw [← hG]
  refine ⟨hne, ?_⟩
  rw [hjet, norm_mul, norm_pow, norm_div, norm_one, Complex.norm_of_nonneg hx.le,
    mul_comm _ ‖r _‖, mul_assoc, ← mul_pow, one_div x, inv_mul_eq_div]
  exact mul_le_mul (le_of_lt hbound)
    (pow_le_pow_left₀ (div_nonneg (JSR.phi_pos hx).le hx.le) (le_of_lt hphi) _)
    (pow_nonneg (div_nonneg (JSR.phi_pos hx).le hx.le) _) (by positivity)

def beta (a : Box D → ℤ) (z : ℝ) (n : ℕ) : ℂ :=
  let u := 1 / (JSR.cubic^[n] z : ℂ)
  aux a u (u * (JSR.phi z : ℂ) ^ (3 ^ n : ℕ))

theorem exists_beta_upper (D : ℕ) {z : ℝ} (hz : 0 < z) :
    ∃ a : Box D → ℤ, a ≠ 0 ∧ ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop,
      beta a z n ≠ 0 ∧ ‖beta a z n‖ * JSR.phi z ^ (3 ^ n * (D ^ 2 + 2 * D)) ≤ B := by
  obtain ⟨a, ha, B, hB, he⟩ := exists_aux_upper D
  refine ⟨a, ha, B, hB, ?_⟩
  filter_upwards [(tendsto_cubic_iterate_of_pos hz).eventually he] with n hn
  simpa only [beta, JSR.phi_cubic_iterate hz, Complex.ofReal_pow, pow_mul] using hn

end JSR.Boettcher
