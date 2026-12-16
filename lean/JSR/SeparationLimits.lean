import JSR.Laurent

/-!
# Comparison of Laurent remainders on integer orbits

Rational polynomials evaluated at integers take values with bounded
denominators. Thus a difference tending to zero vanishes eventually.
The exponential rates of two equal remainders with nonzero leading
coefficients must then agree.
-/

noncomputable section
open Polynomial Filter Topology
namespace JSR.Relations

private theorem denominator (P : ℚ[X]) :
    ∃ d : ℕ, 0 < d ∧ ∀ x : ℕ, ∃ z : ℤ, (d : ℂ) * aeval (x : ℂ) P = z := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha, ha'⟩ := hp
    obtain ⟨b, hb, hb'⟩ := hq
    refine ⟨a*b, by positivity, fun x => ?_⟩
    obtain ⟨u, hu⟩ := ha' x
    obtain ⟨v, hv⟩ := hb' x
    refine ⟨b*u + a*v, ?_⟩
    rw [map_add]
    push_cast
    rw [← hu, ← hv]
    ring
  | monomial n q =>
    refine ⟨q.den, q.den_pos, fun x => ⟨q.num * (x : ℤ) ^ n, ?_⟩⟩
    rw [aeval_monomial, eq_ratCast, Rat.cast_def]
    push_cast
    have := q.den_pos
    field_simp

private theorem eventually_eq_eval (P Q : ℚ[X]) (x y : ℕ → ℕ)
    (h : Tendsto (fun n => aeval (x n : ℂ) P - aeval (y n : ℂ) Q) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, aeval (x n : ℂ) P = aeval (y n : ℂ) Q := by
  obtain ⟨a, ha, ha'⟩ := denominator P
  obtain ⟨b, hb, hb'⟩ := denominator Q
  have hd := (tendsto_const_nhds (x := (a : ℂ) * b)).mul h
  rw [mul_zero] at hd
  filter_upwards [Metric.tendsto_nhds.mp hd 1 one_pos] with n hn
  obtain ⟨u, hu⟩ := ha' (x n)
  obtain ⟨v, hv⟩ := hb' (y n)
  have he : (a : ℂ) * b * (aeval (x n : ℂ) P - aeval (y n : ℂ) Q) =
      (↑((b : ℤ) * u - a * v) : ℂ) := by
    push_cast
    rw [← hu, ← hv]
    ring
  rw [dist_zero_right, he, Complex.norm_intCast] at hn
  have hz : (b : ℤ) * u - a * v = 0 := by
    by_contra hne
    exact hn.not_ge (by exact_mod_cast Int.one_le_abs hne)
  rw [hz, Int.cast_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
    (mul_ne_zero (Nat.cast_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr hb.ne')))

private theorem rate_le {r : ℕ → ℂ} {A B u v : ℝ}
    (ha : 0 < A) (hu : 0 < u)
    (hr : Tendsto (fun n : ℕ => ‖r n‖ * A ^ (3 ^ n : ℕ)) atTop (𝓝 u))
    (hs : Tendsto (fun n : ℕ => ‖r n‖ * B ^ (3 ^ n : ℕ)) atTop (𝓝 v)) :
    B ≤ A := by
  by_contra! h
  have hb := ha.trans h
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha.le hb.le)
    ((div_lt_one hb).mpr h)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (3 : ℕ)))
  have he := hs.mul ht
  rw [mul_zero] at he
  apply hu.ne'
  refine tendsto_nhds_unique hr (he.congr' (Eventually.of_forall fun n => ?_))
  dsimp
  rw [div_pow]
  field_simp

theorem equal_rates {P Q : ℚ[X]} {x y : ℕ → ℕ} {r s : ℕ → ℂ} {A B u v : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hu : 0 < u) (hv : 0 < v)
    (hr₀ : Tendsto r atTop (𝓝 0)) (hs₀ : Tendsto s atTop (𝓝 0))
    (hr : Tendsto (fun n : ℕ => ‖r n‖ * A ^ (3 ^ n : ℕ)) atTop (𝓝 u))
    (hs : Tendsto (fun n : ℕ => ‖s n‖ * B ^ (3 ^ n : ℕ)) atTop (𝓝 v))
    (he : ∀ n, aeval (x n : ℂ) P + r n = aeval (y n : ℂ) Q + s n) :
    A = B := by
  have ht := hs₀.sub hr₀
  rw [sub_zero] at ht
  have hp := eventually_eq_eval P Q x y (ht.congr' (Eventually.of_forall fun n => by
    dsimp
    linear_combination -(he n)))
  have h : r =ᶠ[atTop] s := by
    filter_upwards [hp] with n hn
    exact add_left_cancel ((congrArg (· + r n) hn.symm).trans (he n))
  refine le_antisymm (rate_le hb hv hs (hr.congr' ?_)) (rate_le ha hu hr (hs.congr' ?_))
  · filter_upwards [h] with n hn
    rw [hn]
  · filter_upwards [h] with n hn
    rw [hn]

def cubicNat (x : ℕ) : ℕ := x ^ 3 + x

theorem cubicNat_cast (x n : ℕ) : (cubicNat^[n] x : ℝ) = cubic^[n] (x : ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', cubicNat, Function.iterate_succ_apply', cubic]
    push_cast
    rw [ih]

theorem laurent_orbit {x a : ℕ} (hx : 0 < x) (ha : ¬ 3 ∣ a) :
    ∃ (P : ℚ[X]) (r : ℕ → ℂ) (u : ℝ), 0 < u ∧ Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => ‖r n‖ *
        (phi x ^ (if Even a then 2 else 1 : ℕ)) ^ (3 ^ n : ℕ)) atTop (𝓝 u) ∧
      ∀ n, aeval (cubicNat^[n] x : ℂ) P + r n = ((phi x ^ a : ℝ) : ℂ) ^ (3 ^ n : ℕ) := by
  obtain ⟨P, σ, hσ, _, _, h⟩ := Boettcher.laurent a ha
  let X := fun n : ℕ => cubic^[n] (x : ℝ)
  let r := fun n : ℕ => ((phi (X n) : ℂ) ^ a - aeval (X n : ℂ) P)
  let e : ℕ := if Even a then 2 else 1
  have hh : 0 < (x : ℝ) := by positivity
  have hp (n) : 0 < X n := cubic_iterate_pos hh n
  have ht : Tendsto X atTop atTop := tendsto_cubic_iterate_of_pos hh
  have he : e ≠ 0 := by unfold e; split <;> decide
  have hr : Tendsto (fun n => r n * (X n : ℂ) ^ e) atTop (𝓝 σ) := h.comp ht
  refine ⟨P, r, ‖σ‖, norm_pos_iff.mpr hσ, ?_, ?_, fun n => ?_⟩
  · have hz := (((tendsto_pow_atTop he).comp ht).inv_tendsto_atTop).ofReal
    have h0 := hr.mul hz
    rw [Complex.ofReal_zero, mul_zero] at h0
    refine h0.congr' (Eventually.of_forall fun n => ?_)
    simp [(hp n).ne']
  · have hf := hr.norm.mul ((tendsto_phi_div.comp ht).pow e)
    rw [one_pow, mul_one] at hf
    refine hf.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [Function.comp_apply]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hp n).le, div_pow,
      mul_assoc, mul_div_cancel₀ _ (pow_pos (hp n) e).ne']
    unfold X
    rw [phi_cubic_iterate hh, ← pow_mul, ← pow_mul, Nat.mul_comm]
  · unfold r X
    rw [← Complex.ofReal_natCast, cubicNat_cast, add_sub_cancel, phi_cubic_iterate hh]
    push_cast
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]

end JSR.Relations
