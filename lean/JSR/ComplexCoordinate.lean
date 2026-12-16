import JSR.Coordinate
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Holomorphic normalization at infinity

The Taylor branch of the logarithm on the unit disc about one is the
restriction of the principal complex logarithm. The change of variable
`t = 1 / z ^ 2` makes the correction holomorphic at zero.
-/

noncomputable section
open Filter Topology

namespace JSR.Boettcher

def cubic (z : ℂ) : ℂ := z ^ 3 + z

def tau (t : ℂ) : ℂ := t ^ 3 / (1 + t) ^ 2

variable {t z : ℂ}

theorem norm_tau_le (ht : ‖t‖ ≤ 1 / 2) : ‖tau t‖ ≤ ‖t‖ := by
  have h := norm_sub_le_norm_add (1 : ℂ) t
  rw [norm_one] at h
  have hp : 0 < ‖1 + t‖ := by linarith
  rw [tau, norm_div, norm_pow, norm_pow, div_le_iff₀ (by positivity),
    show ‖t‖ ^ 3 = ‖t‖ * ‖t‖ ^ 2 by ring]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg t) (by linarith) 2) (norm_nonneg t)

theorem norm_tau_le_sixteenth (ht : ‖t‖ ≤ 1 / 5) : ‖tau t‖ ≤ ‖t‖ / 16 := by
  have h := norm_sub_le_norm_add (1 : ℂ) t
  rw [norm_one] at h
  have h' : 4 * ‖t‖ ≤ ‖1 + t‖ := by linarith
  have hp : 0 < ‖1 + t‖ := by linarith
  rw [tau, norm_div, norm_pow, norm_pow, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h' 2) (norm_nonneg t)]

theorem norm_tau_iterate_le (ht : ‖t‖ ≤ 1 / 2) (n : ℕ) : ‖tau^[n] t‖ ≤ ‖t‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (norm_tau_le (ih.trans ht)).trans ih

theorem tau_iterate_slitPlane (ht : ‖t‖ ≤ 1 / 2) (n : ℕ) :
    1 + tau^[n] t ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_of_norm_lt_one ((norm_tau_iterate_le ht n).trans_lt (by linarith))

theorem analyticAt_tau_iterate (ht : ‖t‖ ≤ 1 / 2) (n : ℕ) :
    AnalyticAt ℂ (tau^[n]) t := by
  induction n with
  | zero => exact analyticAt_id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact (ih.fun_pow 3).fun_div ((analyticAt_const.fun_add ih).fun_pow 2)
      (pow_ne_zero 2 (Complex.slitPlane_ne_zero (tau_iterate_slitPlane ht n)))

def Kterm (n : ℕ) (t : ℂ) : ℂ :=
  (1 / 3 : ℂ) ^ n * (Complex.log (1 + tau^[n] t) / 3)

def K (t : ℂ) : ℂ := ∑' n, Kterm n t

theorem norm_Kterm_le (ht : ‖t‖ ≤ 1 / 2) (n : ℕ) : ‖Kterm n t‖ ≤ (1 / 3 : ℝ) ^ n := by
  have h := (norm_tau_iterate_le ht n).trans ht
  rw [Kterm, norm_mul, norm_pow, norm_div, norm_div, norm_one, Complex.norm_ofNat]
  apply mul_le_of_le_one_right (by positivity)
  linarith [Complex.norm_log_one_add_half_le_self h]

theorem hasSum_K (ht : ‖t‖ ≤ 1 / 2) : HasSum (fun n => Kterm n t) (K t) :=
  (Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) (norm_Kterm_le ht)).hasSum

theorem tendstoUniformlyOn_K :
    TendstoUniformlyOn (fun s : Finset ℕ => fun t => ∑ n ∈ s, Kterm n t)
      K atTop {t : ℂ | ‖t‖ ≤ 1 / 2} :=
  tendstoUniformlyOn_tsum (f := Kterm)
    (summable_geometric_of_lt_one (r := 1 / 3) (by norm_num) (by norm_num))
    (fun n _ ht => norm_Kterm_le ht n)

theorem analyticAt_Kterm (ht : ‖t‖ ≤ 1 / 2) (n : ℕ) : AnalyticAt ℂ (Kterm n) t := by
  have h := analyticAt_tau_iterate ht n
  have hl := (analyticAt_const (v := (1 : ℂ)) |>.fun_add h).clog (tau_iterate_slitPlane ht n)
  exact analyticAt_const.fun_mul (hl.fun_div analyticAt_const (by norm_num))

theorem analyticOnNhd_K : AnalyticOnNhd ℂ K {t : ℂ | ‖t‖ < 1 / 2} := by
  have ho : IsOpen {t : ℂ | ‖t‖ < 1 / 2} := isOpen_lt continuous_norm continuous_const
  apply DifferentiableOn.analyticOnNhd _ ho
  apply Complex.differentiableOn_tsum_of_summable_norm (F := Kterm)
    (summable_geometric_of_lt_one (r := 1 / 3) (by norm_num) (by norm_num)) _ ho
  · exact fun n _ ht => norm_Kterm_le (le_of_lt ht) n
  · exact fun n _ ht => (analyticAt_Kterm (le_of_lt ht) n).differentiableAt.differentiableWithinAt

@[simp] theorem K_zero : K 0 = 0 := by
  have h : ∀ n : ℕ, tau^[n] 0 = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [tau]
  simp [K, Kterm, h]

theorem K_eq (ht : ‖t‖ ≤ 1 / 2) : 3 * K t = Complex.log (1 + t) + K (tau t) := by
  have h : (fun n => Kterm (n + 1) t) = fun n => (1 / 3 : ℂ) * Kterm n (tau t) := by
    funext n
    rw [Kterm, Kterm, Function.iterate_succ_apply, pow_succ]
    ring
  rw [K, (hasSum_K ht).summable.tsum_eq_zero_add, h, tsum_mul_left, K]
  simp only [Kterm, pow_zero, Function.iterate_zero_apply]
  ring

theorem K_ofReal {r : ℝ} (hr : 0 ≤ r) : K r = JSR.K r := by
  have h : ∀ n : ℕ, tau^[n] ↑r = ↑(JSR.tau^[n] r) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      simp [tau, JSR.tau]
  rw [JSR.K, Complex.ofReal_tsum, K]
  apply tsum_congr
  intro n
  have h' := (JSR.tau_iterate_bounds hr n).1
  rw [Kterm, h, JSR.Kterm, Complex.ofReal_mul, Complex.ofReal_div (Real.log _),
    Complex.ofReal_log (by positivity)]
  push_cast
  rfl

def phi (z : ℂ) : ℂ := z * Complex.exp (K (1 / z ^ 2))

/-- The local power series germ used in the auxiliary polynomial argument. -/
def G (u : ℂ) : ℂ := Complex.exp (K (u ^ 2))

@[simp] theorem G_zero : G 0 = 1 := by simp [G]

theorem analyticAt_G {u : ℂ} (hu : ‖u‖ < 1 / 2) : AnalyticAt ℂ G u := by
  have h : ‖u ^ 2‖ < 1 / 2 := by rw [norm_pow]; nlinarith [norm_nonneg u]
  exact ((analyticOnNhd_K (u ^ 2) h).comp
    (f := fun w : ℂ => w ^ 2) (analyticAt_id.fun_pow 2)).cexp

theorem G_eq {u : ℂ} (hu : u ≠ 0) : G u = u * phi (1 / u) := by
  simp [G, phi, hu]

theorem phi_ofReal (r : ℝ) : phi r = JSR.phi r := by
  rw [phi, JSR.phi, Complex.ofReal_mul, Complex.ofReal_exp, ← K_ofReal (by positivity)]
  push_cast
  rfl

theorem norm_cubic_gt (hz : 2 < ‖z‖) : ‖z‖ < ‖cubic z‖ := by
  have h := norm_sub_le_norm_add (z ^ 3) z
  rw [norm_pow] at h
  have h' : 4 < ‖z‖ ^ 2 := by nlinarith
  unfold cubic
  nlinarith [mul_lt_mul_of_pos_left h' (show 0 < ‖z‖ by linarith)]

theorem norm_inv_sq_lt (hz : 2 < ‖z‖) : ‖1 / z ^ 2‖ < 1 / 2 := by
  rw [norm_div, norm_one, norm_pow]
  exact one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)

theorem ne_zero_of_norm_gt (hz : 2 < ‖z‖) : z ≠ 0 :=
  norm_pos_iff.mp (by linarith)

theorem analyticAt_phi (hz : 2 < ‖z‖) : AnalyticAt ℂ phi z := by
  have h : AnalyticAt ℂ (fun w : ℂ => 1 / w ^ 2) z :=
    analyticAt_const.fun_div (analyticAt_id.fun_pow 2) (pow_ne_zero 2 (ne_zero_of_norm_gt hz))
  exact analyticAt_id.fun_mul
    ((analyticOnNhd_K _ (norm_inv_sq_lt hz)).comp (f := fun w : ℂ => 1 / w ^ 2) h).cexp

theorem tau_inv_sq (hz : 2 < ‖z‖) : tau (1 / z ^ 2) = 1 / (cubic z) ^ 2 := by
  have hn := ne_zero_of_norm_gt hz
  have h : cubic z = z ^ 3 * (1 + 1 / z ^ 2) := by
    unfold cubic
    field_simp
  rw [tau, h, mul_pow, div_pow, one_pow, div_div, ← pow_mul, ← pow_mul]

theorem phi_cubic (hz : 2 < ‖z‖) : phi (cubic z) = phi z ^ 3 := by
  have hn := ne_zero_of_norm_gt hz
  have hd := Complex.slitPlane_ne_zero
    (Complex.mem_slitPlane_of_norm_lt_one ((norm_inv_sq_lt hz).trans (by norm_num)))
  rw [phi, phi, mul_pow, ← Complex.exp_nat_mul, Nat.cast_ofNat,
    K_eq (norm_inv_sq_lt hz).le, Complex.exp_add, Complex.exp_log hd, tau_inv_sq hz,
    ← mul_assoc]
  congr 1
  unfold cubic
  field_simp

theorem tendsto_phi_div :
    Tendsto (fun z => phi z / z) (cocompact ℂ) (𝓝 1) := by
  have hu : Tendsto (fun z : ℂ => 1 / z) (cocompact ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [one_div, norm_inv]
    exact (tendsto_norm_cocompact_atTop (E := ℂ)).inv_tendsto_atTop
  have hg := (analyticAt_G (u := 0) (by norm_num)).continuousAt.tendsto.comp hu
  rw [G_zero] at hg
  refine hg.congr' ?_
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually
    (eventually_gt_atTop 2)] with z hz
  simp [G, phi, mul_div_cancel_left₀ _ (ne_zero_of_norm_gt hz)]

end JSR.Boettcher
