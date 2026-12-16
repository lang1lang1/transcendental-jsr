import JSR.Flat
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Transcendence of the Böttcher function

A polynomial relation near infinity would extend along the positive real
axis. After removing the factor `Y - 1`, the specialization at `Y = 1`
would be a nonzero polynomial in `X`. At the positive inverse iterates of
one its values would decay faster than any fixed power of `X`.
-/

noncomputable section
open Polynomial Filter Topology
open scoped Polynomial.Bivariate

namespace JSR

section Analytic

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAlgebra 𝕜 ℂ] {f g : E → ℂ} {z : E}

theorem analyticAt_eval (hf : AnalyticAt 𝕜 f z) (p : ℂ[X]) :
    AnalyticAt 𝕜 (fun t => p.eval (f t)) z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.fun_add hq
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial, eval_mul, eval_C, eval_pow, eval_X]
    exact analyticAt_const.fun_mul (hf.fun_pow n)

theorem analyticAt_evalEval (hf : AnalyticAt 𝕜 f z) (hg : AnalyticAt 𝕜 g z) (P : ℂ[X][Y]) :
    AnalyticAt 𝕜 (fun t => P.evalEval (f t) (g t)) z := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [evalEval_add]
    exact hp.fun_add hq
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial, evalEval_mul, evalEval_C, evalEval_pow, evalEval_X]
    exact (analyticAt_eval hf a).fun_mul (hg.fun_pow n)

end Analytic

theorem phi_relation_extend {P : ℂ[X][Y]}
    (h : ∀ᶠ x : ℝ in atTop, P.evalEval (x : ℂ) (phi x) = 0) :
    ∀ x : ℝ, 0 < x → P.evalEval (x : ℂ) (phi x) = 0 := by
  have ha : AnalyticOnNhd ℝ (fun x : ℝ => P.evalEval (x : ℂ) (phi x)) (Set.Ioi 0) := by
    intro x hx
    have h₁ : AnalyticAt ℝ (fun y : ℝ => (↑y : ℂ)) x := Complex.ofRealCLM.analyticAt x
    have h₂ : AnalyticAt ℝ (fun y : ℝ => (↑(phi y) : ℂ)) x :=
      (Complex.ofRealCLM.analyticAt _).comp (f := phi) (analyticAt_phi hx)
    exact analyticAt_evalEval h₁ h₂ P
  obtain ⟨a, ha'⟩ := eventually_atTop.1 h
  obtain ⟨b, hb⟩ := exists_gt (max 0 a)
  have hzero : AnalyticOnNhd ℝ (fun _ : ℝ => (0 : ℂ)) (Set.Ioi 0) :=
    fun _ _ => analyticAt_const
  have hb' := (max_lt_iff.mp hb)
  have hlocal : (fun x : ℝ => P.evalEval (x : ℂ) (phi x)) =ᶠ[𝓝 b] (fun _ => 0) :=
    (lt_mem_nhds hb'.2).mono fun x hx => ha' x (le_of_lt hx)
  exact fun _ hx => ha.eqOn_of_preconnected_of_eventuallyEq hzero isPreconnected_Ioi
    (show b ∈ Set.Ioi 0 from hb'.1) hlocal hx

namespace InverseOrbit

theorem tendsto_evalEval (P : ℂ[X][Y]) :
    Tendsto (fun n => P.evalEval (point n : ℂ) (phi (point n))) atTop (𝓝 (P.evalEval 0 1)) := by
  have h₁ : AnalyticAt ℂ (fun z : ℂ × ℂ => z.1) (0, 1) :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  have h₂ : AnalyticAt ℂ (fun z : ℂ × ℂ => z.2) (0, 1) :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
  have hx : Tendsto (fun n => (↑(point n) : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp tendsto_point
  have hy : Tendsto (fun n => (↑(phi (point n)) : ℂ)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp tendsto_phi
  exact (analyticAt_evalEval h₁ h₂ P).continuousAt.tendsto.comp (hx.prodMk_nhds hy)

theorem eval_one_eq_zero {P : ℂ[X][Y]}
    (h : ∀ n, P.evalEval (point n : ℂ) (phi (point n)) = 0) :
    P.eval 1 = 0 := by
  by_contra hp
  obtain ⟨p, he, hd⟩ := (P.eval 1).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  let m := rootMultiplicity 0 (P.eval 1)
  have hfac : P.eval 1 = X ^ m * p := by simpa [m] using he
  obtain ⟨Q, hQ⟩ := X_sub_C_dvd_sub_C_eval (p := P) (a := 1)
  have hlim : Tendsto (fun n => p.eval (point n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    have hr : Tendsto (fun n => (↑(ratio m n) : ℂ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp (tendsto_ratio m)
    have ht := (hr.neg.mul (tendsto_evalEval Q))
    rw [neg_zero, zero_mul] at ht
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    have he' := congrArg (evalEval (point n : ℂ) (phi (point n))) hQ
    simp only [evalEval_sub, h, evalEval_C, hfac, eval_mul, eval_pow, eval_X,
      evalEval_mul, evalEval_X, eval_one, zero_sub] at he'
    have hn : (↑(point n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (point_pos n).ne'
    dsimp only [ratio]
    push_cast
    field_simp
    linear_combination he'
  have hlim' := tendsto_evalEval (C p)
  simp only [evalEval_C] at hlim'
  exact hd (dvd_iff_isRoot.mpr (tendsto_nhds_unique hlim' hlim))

end InverseOrbit

/-- No nonzero complex polynomial relation holds on any positive real tail. -/
theorem phi_transcendental_function {P : ℂ[X][Y]}
    (h : ∀ᶠ x : ℝ in atTop, P.evalEval (x : ℂ) (phi x) = 0) : P = 0 := by
  by_contra hp
  obtain ⟨Q, he, hd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 1
  have hQ : ∀ x : ℝ, 0 < x → Q.evalEval (x : ℂ) (phi x) = 0 := by
    intro x hx
    have hz := phi_relation_extend h x hx
    have hn : (↑(phi x) : ℂ) - 1 ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr (one_lt_phi hx)).ne'
    rw [he, evalEval_mul, evalEval_pow, evalEval_sub, evalEval_X, evalEval_C, eval_one] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hn)
  exact hd (dvd_iff_isRoot.mpr (InverseOrbit.eval_one_eq_zero fun n =>
    hQ _ (InverseOrbit.point_pos n)))

end JSR
