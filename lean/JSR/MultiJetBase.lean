import JSR.MultiDefs

/-!
# Rational jets in the inverse Böttcher parameter

Near zero put `q(u) = u / G(u)`. For an analytic function with rational
jets, subtracting its value at zero and dividing by q preserves this class.
Iteration gives the coefficients of every power of the inverse function.
-/

noncomputable section
open Filter Topology Polynomial
namespace JSR.Multi

open Boettcher (G G_zero analytic_G ev analyticAt_ev)

def q (u : ℂ) : ℂ := u / G u

theorem analytic_q : AnalyticAt ℂ q 0 :=
  analyticAt_id.fun_div analytic_G (by simp [G_zero])

theorem extend_eq {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (he : f =ᶠ[𝓝[≠] 0] g) : f =ᶠ[𝓝 0] g := by
  have h0 := tendsto_nhds_unique_of_eventuallyEq
    hf.continuousAt.continuousWithinAt hg.continuousAt.continuousWithinAt he
  filter_upwards [eventually_nhdsWithin_iff.mp he] with x hx
  by_cases h : x = 0
  · exact h ▸ h0
  · exact hx h

/-- Rational polynomial approximation up to arbitrary finite order. -/
def RationalJets (f : ℂ → ℂ) : Prop :=
  ∀ N : ℕ, ∃ p : ℚ[X], ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧
    ∀ᶠ u in 𝓝 (0 : ℂ), f u - ev p u = u ^ N * r u

theorem RationalJets.mul {f g : ℂ → ℂ} (hf : RationalJets f) (hg : RationalJets g)
    (ha : AnalyticAt ℂ g 0) : RationalJets (fun u => f u * g u) := by
  intro N
  obtain ⟨p,r,hr,he⟩ := hf N
  obtain ⟨p',r',hr',he'⟩ := hg N
  refine ⟨p*p', fun u => r u * g u + ev p u * r' u,
    (hr.fun_mul ha).fun_add ((analyticAt_ev _).fun_mul hr'), ?_⟩
  filter_upwards [he,he'] with u hu hu'
  rw [show ev (p*p') u = ev p u * ev p' u from eval₂_mul ..]
  linear_combination g u * hu + ev p u * hu'

theorem RationalJets.value {f : ℂ → ℂ} (hf : RationalJets f) :
    ∃ a : ℚ, (a : ℂ) = f 0 := by
  obtain ⟨p,r,hr,he⟩ := hf 1
  have h := he.self_of_nhds
  rw [pow_one, zero_mul, sub_eq_zero, ev, eval₂_at_zero] at h
  exact ⟨_, h.symm⟩

theorem RationalJets.divide {f r : ℂ → ℂ} (hf : RationalJets f) (hr : AnalyticAt ℂ r 0)
    (he : ∀ u, f u = f 0 + u * r u) : RationalJets r := by
  intro N
  obtain ⟨p, b, hb, hj⟩ := hf (N+1)
  obtain ⟨t,ht⟩ := X_sub_C_dvd_sub_C_eval (a := 0) (p := p)
  have h0 := hj.self_of_nhds
  rw [zero_pow (by omega), zero_mul, sub_eq_zero] at h0
  have hev (u : ℂ) : ev p u - ev p 0 = u * ev t u := by
    have h := congrArg (fun s => ev s u) ht
    simpa [ev, eval₂_sub, eval₂_mul, eval₂_C, eval₂_at_zero, coeff_zero_eq_eval_zero] using h
  refine ⟨t,b,hb,extend_eq (hr.fun_sub (analyticAt_ev _))
    ((analyticAt_id.fun_pow _).fun_mul hb) ?_⟩
  filter_upwards [self_mem_nhdsWithin, hj.filter_mono nhdsWithin_le_nhds] with u hu hj'
  rw [he u, h0, pow_succ] at hj'
  apply mul_left_cancel₀ (show u ≠ 0 from hu)
  linear_combination hj' + hev u

theorem rational_G : RationalJets G := by
  intro N
  obtain ⟨p,_,h⟩ := Boettcher.exists_rational_jet N
  exact ⟨p,h⟩

structure RationalGerm where
  f : ℂ → ℂ
  an : AnalyticAt ℂ f 0
  rat : RationalJets f

namespace RationalGerm

def drop (g : RationalGerm) : RationalGerm :=
  let h := Boettcher.analytic_linear g.an
  ⟨fun u => h.choose u * G u, h.choose_spec.1.fun_mul analytic_G,
    (g.rat.divide h.choose_spec.1 h.choose_spec.2).mul rational_G analytic_G⟩

def constant (g : RationalGerm) := g.rat.value.choose

theorem constant_eq (g : RationalGerm) : (g.constant : ℂ) = g.f 0 :=
  g.rat.value.choose_spec

theorem drop_eq (g : RationalGerm) (u : ℂ) (hu : G u ≠ 0) :
    g.f u = (g.constant : ℂ) + q u * g.drop.f u := by
  let h := Boettcher.analytic_linear g.an
  rw [constant_eq, h.choose_spec.2 u]
  change _ = _ + (u / G u) * (h.choose u * G u)
  field_simp

def power (e : ℕ) : RationalGerm :=
  ⟨fun u => u ^ e, analyticAt_id.fun_pow _, fun _ => ⟨X ^ e, fun _ => 0,
    analyticAt_const, by simp [ev, eval₂_pow]⟩⟩

end RationalGerm

def residual (e n : ℕ) := RationalGerm.drop^[n] (RationalGerm.power e)
def coeff (e n : ℕ) : ℚ := (residual e n).constant

theorem residual_zero (e : ℕ) (u : ℂ) : (residual e 0).f u = u ^ e := rfl

theorem residual_step (e n : ℕ) (u : ℂ) (hu : G u ≠ 0) :
    (residual e n).f u = (coeff e n : ℂ) + q u * (residual e (n+1)).f u := by
  rw [show residual e (n+1) = (residual e n).drop from Function.iterate_succ_apply' ..]
  exact (residual e n).drop_eq u hu

theorem residual_start (e n : ℕ) (hn : n ≤ e) :
    (residual e n).f =ᶠ[𝓝 0] fun u => u ^ (e-n) * G u ^ n := by
  induction n with
  | zero => simp [Filter.EventuallyEq, residual_zero]
  | succ n ih =>
    specialize ih (by omega)
    have hz : (coeff e n : ℂ) = 0 := by
      rw [coeff, RationalGerm.constant_eq, ih.eq_of_nhds, zero_pow (by omega), zero_mul]
    apply extend_eq (residual e (n+1)).an
      ((analyticAt_id.fun_pow _).fun_mul (analytic_G.fun_pow _))
    filter_upwards [self_mem_nhdsWithin, ih.filter_mono nhdsWithin_le_nhds,
      (analytic_G.continuousAt.eventually_ne (show G 0 ≠ 0 by simp [G_zero])).filter_mono
        nhdsWithin_le_nhds] with u hu he hg
    have hu' : u ≠ 0 := hu
    have h := residual_step e n u hg
    rw [he, hz, zero_add, q, show e-n = e-(n+1)+1 by omega, pow_succ] at h
    rw [pow_succ (G u) n]
    field_simp at h
    simpa only [id_eq, mul_assoc] using h.symm

theorem coeff_low (e n : ℕ) (hn : n < e) : coeff e n = 0 := by
  have he : (coeff e n : ℂ) = 0 := by
    rw [coeff, RationalGerm.constant_eq, (residual_start e n hn.le).eq_of_nhds,
      zero_pow (by omega), zero_mul]
  exact_mod_cast he

theorem coeff_diag (e : ℕ) : coeff e e = 1 := by
  have he : (coeff e e : ℂ) = 1 := by
    rw [coeff, RationalGerm.constant_eq, (residual_start e e le_rfl).eq_of_nhds]
    simp [G_zero]
  exact_mod_cast he

theorem expansion (e N : ℕ) (u : ℂ) (hu : G u ≠ 0) :
    u ^ e - ∑ n ∈ Finset.range N, (coeff e n : ℂ) * q u ^ n =
      q u ^ N * (residual e N).f u := by
  induction N with
  | zero => simp [residual_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, residual_step e N u hu, pow_succ]
    ring

end JSR.Multi
