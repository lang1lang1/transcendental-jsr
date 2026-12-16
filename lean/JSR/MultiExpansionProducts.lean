import JSR.MultiDefs

/-!
# Simultaneous approximation by products of truncated jets

The truncation of each coordinate is bounded and its error is little-o
of the prescribed exponential scale. The same estimate holds for any
fixed product of such truncations.
-/

noncomputable section
open Asymptotics Filter Finset
open scoped Classical
namespace JSR.Multi

theorem scale_pos (l : ℝ) (n : ℕ) : 0 < scale l n := by unfold scale; positivity

private theorem scale_zero : scale 0 = fun _ => 1 := by funext n; simp [scale]

theorem scale_isLittleO {u v : ℝ} (h : u < v) : scale v =o[atTop] scale u := by
  apply (isLittleO_iff_tendsto (fun n hn => ((scale_pos u n).ne' hn).elim)).mpr
  have hp : 0 ≤ Real.exp (-v) / Real.exp (-u) := by positivity
  have hl : Real.exp (-v) / Real.exp (-u) < 1 := by
    rw [div_lt_one (Real.exp_pos _), Real.exp_lt_exp]
    linarith
  simpa [scale, div_pow, Function.comp_def] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hp hl).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (3 : ℕ)))

theorem scale_isBigO {u v : ℝ} (h : u ≤ v) : scale v =O[atTop] scale u := by
  rcases h.eq_or_lt with rfl | ht
  · exact isBigO_refl _ _
  · exact (scale_isLittleO ht).isBigO

private theorem approx_product {ι : Type} (s : Finset ι) {f g : ι → ℕ → ℂ} {B : ℝ}
    (hf : ∀ i, f i =O[atTop] fun _ => (1 : ℝ))
    (hg : ∀ i, g i =O[atTop] fun _ => (1 : ℝ))
    (hd : ∀ i, (fun n => f i n - g i n) =o[atTop] scale B) :
    (fun n => (∏ i ∈ s, f i n) - ∏ i ∈ s, g i n) =o[atTop] scale B := by
  have hb (t : Finset ι) : (fun n => ∏ i ∈ t, g i n) =O[atTop] fun _ => (1 : ℝ) := by
    induction t using Finset.induction_on with
    | empty => simpa using (isBigO_const_one (1 : ℂ) (atTop : Filter ℕ) (F := ℝ))
    | insert i t hi ih => simpa only [prod_insert hi, one_mul] using (hg i).mul ih
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h₁ := ((hf i).mul_isLittleO ih).congr_right (fun n => one_mul (scale B n))
    have h₂ := ((hd i).mul_isBigO (hb s)).congr_right (fun n => mul_one (scale B n))
    apply (h₁.add h₂).congr_left
    intro n
    rw [prod_insert hi, prod_insert hi]
    ring

variable {ι : Type} [Fintype ι] {l : ι → ℝ} {X : ι → ℕ → ℂ} {c : ι → ℕ → ℕ → ℚ}
    {D N : ℕ} {B : ℝ}

def truncJet (l : ℝ) (c : ℕ → ℕ → ℚ) (e N n : ℕ) : ℂ :=
  ∑ m : Fin N, (c e m.val : ℂ) * (scale l n : ℂ) ^ m.val

private theorem approx_monomial (hl : ∀ i, 0 < l i) (hj : ∀ i, Jet (l i) (X i) (c i))
    (hN : ∀ i, B < l i * N) (e : Box ι D) :
    (fun n => (∏ i, X i n ^ (e i).val) -
      ∏ i, truncJet (l i) (c i) (e i).val N n) =o[atTop] scale B := by
  have hf (i : ι) : (fun n => X i n ^ (e i).val) =O[atTop] fun _ => (1 : ℝ) := by
    simpa [scale_zero] using (hj i).2.2 (e i).val 0
  have hd (i : ι) : (fun n => X i n ^ (e i).val - truncJet (l i) (c i) (e i).val N n)
      =O[atTop] scale (l i * N) := by
    simpa only [truncJet, sum_range] using (hj i).2.2 (e i).val N
  apply approx_product (f := fun i n => X i n ^ (e i).val)
    (g := fun i => truncJet (l i) (c i) (e i).val N) _ hf
  · intro i
    have ht := (hd i).trans (scale_isBigO (mul_nonneg (hl i).le (Nat.cast_nonneg N)))
    have ht' : (fun n => X i n ^ (e i).val - truncJet (l i) (c i) (e i).val N n)
        =O[atTop] fun _ => (1 : ℝ) := by rwa [scale_zero] at ht
    exact ht'.congr_of_sub.mp (hf i)
  · exact fun i => (hd i).trans_isLittleO (scale_isLittleO (hN i))

theorem approx_box (hl : ∀ i, 0 < l i) (hj : ∀ i, Jet (l i) (X i) (c i))
    (hN : ∀ i, B < l i * N) (a : Box ι D → ℤ) :
    (fun n => evalBox X a n - ∑ e, (a e : ℂ) *
      ∏ i, truncJet (l i) (c i) (e i).val N n) =o[atTop] scale B := by
  have h := IsLittleO.fun_sum (s := univ) fun e _ =>
    (approx_monomial hl hj hN e).const_mul_left (a e : ℂ)
  simpa only [mul_sub, sum_sub_distrib, evalBox] using h

theorem scale_prod (l : ι → ℝ) (m : Box ι N) (n : ℕ) :
    (∏ i, (scale (l i) n : ℂ) ^ (m i).val) = (scale (wt l m) n : ℂ) := by
  unfold scale wt
  rw [← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_pow, Complex.ofReal_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [show -(l i * ((m i).val : ℝ)) = ((m i).val : ℝ) * -l i by ring, Real.exp_nat_mul]
  push_cast
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

theorem truncJet_product (l : ι → ℝ) (c : ι → ℕ → ℕ → ℚ) (e : Box ι D) (N n : ℕ) :
    (∏ i, truncJet (l i) (c i) (e i).val N n) =
    ∑ m : Box ι N, ((∏ i, c i (e i).val (m i).val : ℚ) : ℂ) * scale (wt l m) n := by
  unfold truncJet
  rw [Fintype.prod_sum (κ := fun _ : ι => Fin N)]
  refine sum_congr rfl fun m _ => ?_
  rw [prod_mul_distrib, scale_prod, Rat.cast_prod]

end JSR.Multi
