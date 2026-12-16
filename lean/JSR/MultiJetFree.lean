import JSR.MultiJetBase

/-!
# Absence of polynomial relations among the inverse jets

Subtracting and shifting a polynomial in u and q yields a sequence of
analytic functions. If every coefficient vanished, the original germ
would have infinite order. A nonzero polynomial with this property would
give a polynomial relation for the Böttcher coordinate.
-/

noncomputable section
open Filter Topology Polynomial Finset
open scoped Polynomial.Bivariate

namespace JSR.Multi
open Boettcher (G G_zero analytic_G)

def shifted (e s n : ℕ) (u : ℂ) : ℂ :=
  if s ≤ n then (residual e (n-s)).f u else u ^ e * q u ^ (s-n)

theorem analytic_shifted (e s n : ℕ) : AnalyticAt ℂ (shifted e s n) 0 := by
  unfold shifted
  by_cases h : s ≤ n
  · simp only [h, ite_true]
    exact (residual e _).an
  · simp only [h, ite_false]
    exact (analyticAt_id.fun_pow _).fun_mul (analytic_q.fun_pow _)

theorem shifted_zero (e s : ℕ) (u : ℂ) :
    shifted e s 0 u = u ^ e * q u ^ s := by
  cases s <;> simp [shifted, residual_zero]

theorem shifted_step (e s n : ℕ) (u : ℂ) (hu : G u ≠ 0) :
    shifted e s n u =
      (if s ≤ n then (coeff e (n-s) : ℂ) else 0) + q u * shifted e s (n+1) u := by
  unfold shifted
  by_cases h : s ≤ n
  · have h' : s ≤ n+1 := by omega
    simp only [h, h', ite_true, show n+1-s = n-s+1 by omega]
    exact residual_step _ _ _ hu
  · by_cases h' : s ≤ n+1
    · have hs : s = n+1 := by omega
      subst s
      simp [residual_zero, mul_comm]
    · simp only [h, h', ite_false, zero_add, show s-n = s-(n+1)+1 by omega, pow_succ]
      ring

variable {J : Type} [Fintype J] (a : J → ℤ) (e s : J → ℕ)

def linearResidue (n : ℕ) (u : ℂ) : ℂ := ∑ j, (a j : ℂ) * shifted (e j) (s j) n u

theorem analytic_linearResidue (n : ℕ) : AnalyticAt ℂ (linearResidue a e s n) 0 :=
  Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.fun_mul (analytic_shifted _ _ _)

theorem linearResidue_step (n : ℕ)
    (h : (∑ j, if s j ≤ n then (a j : ℚ) * coeff (e j) (n - s j) else 0) = 0)
    (u : ℂ) (hu : G u ≠ 0) :
    linearResidue a e s n u = q u * linearResidue a e s (n+1) u := by
  have h' := congrArg (Rat.castHom ℂ) h
  simp only [map_sum, apply_ite (Rat.castHom ℂ), map_mul, map_intCast, map_zero, Rat.coe_castHom] at h'
  simp only [linearResidue, shifted_step _ _ n u hu, mul_add, sum_add_distrib, mul_ite, mul_zero]
  rw [h', zero_add, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem infinite_order (h : ∀ n : ℕ,
    (∑ j, if s j ≤ n then (a j : ℚ) * coeff (e j) (n - s j) else 0) = 0) :
    ∀ᶠ u in 𝓝 (0 : ℂ), linearResidue a e s 0 u = 0 := by
  have he (n : ℕ) (u : ℂ) (hu : G u ≠ 0) :
      linearResidue a e s 0 u = q u ^ n * linearResidue a e s n u := by
    induction n with
    | zero => simp
    | succ n ih => rw [ih, linearResidue_step _ _ _ n (h n) _ hu, pow_succ, mul_assoc]
  have horder (n : ℕ) : (n : ℕ∞) ≤ analyticOrderAt (linearResidue a e s 0) 0 := by
    apply (natCast_le_analyticOrderAt (analytic_linearResidue a e s 0)).mpr
    refine ⟨fun u => linearResidue a e s n u / G u ^ n,
      (analytic_linearResidue _ _ _ _).fun_div (analytic_G.fun_pow n) (by simp [G_zero]), ?_⟩
    filter_upwards [analytic_G.continuousAt.eventually_ne (show G 0 ≠ 0 by simp [G_zero])]
      with u hu
    rw [he n u hu, q, div_pow, sub_zero, smul_eq_mul]
    ring
  apply analyticOrderAt_eq_top.mp
  by_contra hn
  have hlt := horder (analyticOrderNatAt (linearResidue a e s 0) 0 + 1)
  rw [← Nat.cast_analyticOrderNatAt hn, ENat.natCast_le_natCast] at hlt
  omega

def reverseRelation : ℂ[X][Y] :=
  ∑ j, C (C (a j : ℂ) * X ^ (univ.sup e - e j)) * Y ^ (univ.sup s - s j)

theorem reverseRelation_ne_zero (hi : Function.Injective (fun j => (e j, s j))) (ha : a ≠ 0) :
    reverseRelation a e s ≠ 0 := by
  classical
  intro he
  apply ha
  funext i
  have hc : ((reverseRelation a e s).coeff (univ.sup s - s i)).coeff
      (univ.sup e - e i) = (a i : ℂ) := by
    rw [reverseRelation, finsetSum_coeff, finsetSum_coeff, sum_eq_single i]
    · simp only [coeff_C_mul_X_pow, ite_true]
    · intro j _ hji
      have hsi := le_sup (f := s) (mem_univ i)
      have hsj := le_sup (f := s) (mem_univ j)
      have hei := le_sup (f := e) (mem_univ i)
      have hej := le_sup (f := e) (mem_univ j)
      rw [coeff_C_mul_X_pow]
      split
      · rw [coeff_C_mul_X_pow, ite_eq_right]
        intro h
        exact hji (hi (Prod.ext (by dsimp; omega) (by dsimp; omega)))
      · exact coeff_zero _
    · simp
  rw [he, coeff_zero, coeff_zero] at hc
  exact_mod_cast hc.symm

theorem q_reciprocal {x : ℝ} (hx : 0 < x) :
    q (1 / (x : ℂ)) = 1 / (JSR.phi x : ℂ) := by
  have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [q, Boettcher.G_eq (one_div_ne_zero hn), one_div_one_div, Boettcher.phi_ofReal]
  field_simp

theorem eval_reverseRelation {x : ℝ} (hx : 0 < x) :
    (reverseRelation a e s).evalEval (x : ℂ) (JSR.phi x) =
      (x : ℂ) ^ univ.sup e * (JSR.phi x : ℂ) ^ univ.sup s *
      linearResidue a e s 0 (1 / (x : ℂ)) := by
  have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hp : (JSR.phi x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (phi_pos hx).ne'
  rw [reverseRelation, evalEval_finsetSum, linearResidue, mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [evalEval_mul, evalEval_C, eval_mul, eval_C, eval_pow, eval_X,
    evalEval_pow, evalEval_X, shifted_zero, q_reciprocal hx, div_pow, one_pow]
  have he : (x : ℂ) ^ univ.sup e = (x : ℂ) ^ (univ.sup e - e j) * (x : ℂ) ^ e j := by
    rw [← pow_add, Nat.sub_add_cancel (le_sup (f := e) (mem_univ j))]
  have hs : (JSR.phi x : ℂ) ^ univ.sup s =
      (JSR.phi x : ℂ) ^ (univ.sup s - s j) * (JSR.phi x : ℂ) ^ s j := by
    rw [← pow_add, Nat.sub_add_cancel (le_sup (f := s) (mem_univ j))]
  rw [he, hs]
  field_simp

theorem free_coeff : Free coeff := by
  intro J _ a e s hi ha
  by_contra! h
  apply reverseRelation_ne_zero a e s hi ha
  apply phi_transcendental_function
  have ht := (tendsto_nhdsWithin_iff.mp Boettcher.tendsto_reciprocal).1
  filter_upwards [ht.eventually (infinite_order _ _ _ h), eventually_gt_atTop (0 : ℝ)]
    with x hx hx'
  rw [eval_reverseRelation _ _ _ hx', hx, mul_zero]

end JSR.Multi
