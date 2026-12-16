import JSR.MultiDefs

/-! # Homogeneous height bounds for several independent coordinates -/

noncomputable section
open NumberField Finset
open scoped Classical

namespace JSR.Multi

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

def Projective (σ : K →+* ℂ) (X : ℕ → ℂ) : Prop :=
  ∃ S : ℝ, 1 ≤ S ∧ ∀ n : ℕ, ∃ t y : K, IsIntegral ℤ t ∧ IsIntegral ℤ y ∧
    house t ≤ S ^ (3 ^ n : ℕ) ∧ house y ≤ S ^ (3 ^ n : ℕ) ∧
    σ y = σ t * X n ∧ σ t ≠ 0

theorem projective_cubic (σ : K →+* ℂ) {z : ℚ} (hz : 0 < z) :
    Projective σ (fun n => 1 / (JSR.cubic^[n] (z : ℝ) : ℂ)) := by
  obtain ⟨S, hS, hs⟩ := Boettcher.exists_orbit_bound hz
  refine ⟨S, hS, fun n => ?_⟩
  obtain ⟨a,b,ha,hb,he,ha',hb'⟩ := hs n
  refine ⟨a, b, isIntegral_intCast _, isIntegral_intCast _, ?_, ?_, ?_, ?_⟩
  · rw [house_intCast, abs_of_pos ha]
    linarith [(show (0 : ℝ) < a by positivity)]
  · rw [house_intCast, abs_of_pos hb]
    linarith [(show (0 : ℝ) < b by positivity)]
  · dsimp only
    rw [map_intCast, map_intCast, he]
    push_cast
    have ha₀ : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hb₀ : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    field_simp
  · rw [map_intCast]
    exact_mod_cast ha.ne'

theorem projective_geometric (σ : K →+* ℂ) (α : K) :
    Projective σ (fun n => σ α ^ (3 ^ n : ℕ)) := by
  have halg : IsAlgebraic ℤ α := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr
    (IsIntegral.of_finite ℚ α).isAlgebraic
  obtain ⟨b, hb, hi⟩ := halg.exists_integral_multiple
  rw [zsmul_eq_mul] at hi
  let S := max 1 (max (house (b : K)) (house ((b : K) * α)))
  have h₁ : house (b : K) ≤ S := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₂ : house ((b : K) * α) ≤ S := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨S, le_max_left _ _, fun n => ?_⟩
  let N := (3 ^ n : ℕ)
  refine ⟨(b : K) ^ N, ((b : K) * α) ^ N, (isIntegral_intCast _).pow _, hi.pow _,
    ?_, ?_, ?_, ?_⟩
  · rw [house_pow]
    exact pow_le_pow_left₀ (house_nonneg _) h₁ N
  · rw [house_pow]
    exact pow_le_pow_left₀ (house_nonneg _) h₂ N
  · simp [map_pow, mul_pow, N]
  · rw [map_pow, map_intCast]
    exact pow_ne_zero _ (by exact_mod_cast hb)

lemma house_products (s : Finset ι) (f : ι → K) :
    house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := house_intCast (K := K) 1
    simp at h
    simp [h]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (house_nonneg _))

section Bound

variable {I : Type} [Fintype I] {D : ℕ}

def mass (a : Box I D → ℤ) : ℝ := ∑ e, |(a e : ℝ)|

def homogenize (a : Box I D → ℤ) (t y : I → K) : K :=
  ∑ e, (a e : K) * ∏ i, t i ^ (D - (e i).val) * y i ^ (e i).val

omit [NumberField K] in
lemma homogenize_integral (a : Box I D → ℤ) {t y : I → K}
    (ht : ∀ i, IsIntegral ℤ (t i)) (hy : ∀ i, IsIntegral ℤ (y i)) :
    IsIntegral ℤ (homogenize a t y) := by
  apply IsIntegral.sum
  intro e _
  exact (isIntegral_intCast _).mul (IsIntegral.prod _ fun i _ =>
    ((ht i).pow _).mul ((hy i).pow _))

omit [NumberField K] in
lemma homogenize_map (a : Box I D → ℤ) (σ : K →+* ℂ)
    {X : I → ℕ → ℂ} {n : ℕ} {t y : I → K}
    (hy : ∀ i, σ (y i) = σ (t i) * X i n) :
    σ (homogenize a t y) = (∏ i, σ (t i) ^ D) * evalBox X a n := by
  rw [homogenize, map_sum, evalBox, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [map_mul, map_intCast, map_prod, map_pow, hy, mul_pow, ← mul_assoc]
  rw [mul_comm (∏ _, _), mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [← pow_add, Nat.sub_add_cancel (e i).isLt.le]

lemma house_homogenize (a : Box I D → ℤ) {t y : I → K} {S : I → ℝ}
    (ht : ∀ i, house (t i) ≤ S i) (hy : ∀ i, house (y i) ≤ S i) :
    house (homogenize a t y) ≤ mass a * (∏ i, S i) ^ D := by
  unfold homogenize mass
  rw [sum_mul, ← prod_pow]
  refine (house_sum_le_sum_house _ _).trans (sum_le_sum fun e _ => ?_)
  apply (house_mul_le _ _).trans
  rw [house_intCast, Int.cast_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (house_products _ _).trans
  refine prod_le_prod₀ (fun i _ => house_nonneg _) fun i _ => ?_
  apply (house_mul_le _ _).trans
  rw [house_pow, house_pow]
  apply (mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (ht i) _)
    (pow_le_pow_left₀ (house_nonneg _) (hy i) _) (by exact pow_nonneg (house_nonneg _) _)
    (pow_nonneg ((house_nonneg _).trans (ht i)) _)).trans
  rw [← pow_add, Nat.sub_add_cancel (e i).isLt.le]

theorem eval_lower (a : Box I D → ℤ) (σ : K →+* ℂ)
    {X : I → ℕ → ℂ} {n : ℕ} {t y : I → K} {S : I → ℝ}
    (ht : ∀ i, IsIntegral ℤ (t i)) (hy : ∀ i, IsIntegral ℤ (y i))
    (ht' : ∀ i, house (t i) ≤ S i) (hy' : ∀ i, house (y i) ≤ S i)
    (hm : ∀ i, σ (y i) = σ (t i) * X i n)
    (ht₀ : ∀ i, σ (t i) ≠ 0) (ha : evalBox X a n ≠ 0) :
    1 ≤ ‖evalBox X a n‖ * mass a ^ (Module.finrank ℚ K - 1) *
      ((∏ i, S i) ^ D) ^ (Module.finrank ℚ K - 1 + 1) := by
  have he := homogenize_map a σ hm
  have hne : homogenize a t y ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact (mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero D (ht₀ i)) ha) he.symm
  have hh := (Boettcher.one_le_norm_integral (homogenize_integral a ht hy) hne).trans
    (norm_norm_le_norm_mul_house_pow _ σ)
  rw [he, norm_mul, norm_prod] at hh
  have h₁ : (∏ i, ‖σ (t i) ^ D‖) ≤ (∏ i, S i) ^ D := by
    rw [← prod_pow]
    refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_embedding_le_house _ σ).trans (ht' i)) D
  have h₂ := pow_le_pow_left₀ (house_nonneg _) (house_homogenize a ht' hy')
    (Module.finrank ℚ K - 1)
  have hp : 0 ≤ ∏ i, S i := prod_nonneg fun i _ => (house_nonneg _).trans (ht' i)
  apply hh.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)) h₂
    (pow_nonneg (house_nonneg _) _) (by positivity)).trans
  rw [mul_pow, pow_succ _ (Module.finrank ℚ K - 1)]
  exact le_of_eq (by ring)

open Filter Topology Asymptotics

theorem rigid_of_projective (σ : K →+* ℂ) (X : I → ℕ → ℂ)
    (hX : ∀ i, Projective σ (X i)) : Rigid X := by
  unfold Projective at hX
  choose S hS hs using hX
  let d := Module.finrank ℚ K - 1
  let R := (∏ i, S i) ^ (d + 1)
  have hR : 1 ≤ R := one_le_pow₀ (one_le_prod₀ fun i _ => hS i)
  have hp : 0 < R := by linarith
  refine ⟨Real.log (R + 1), Real.log_pos (by linarith), ?_⟩
  intro D hD a ha
  obtain ⟨B, hB, hb⟩ := ha.exists_pos
  have hq : 1 < ((R + 1) / R) ^ D := one_lt_pow₀ ((one_lt_div hp).mpr (by linarith)) hD.ne'
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hq).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℕ) < 3 by decide))
  filter_upwards [hb.bound, ht.eventually (eventually_gt_atTop (B * mass a ^ d))]
    with n hn hn'
  by_contra hne
  choose t y ht hy ht' hy' hm ht₀ using fun i => hs i n
  have hl := eval_lower a σ (X := X) ht hy ht' hy' hm ht₀ hne
  have he : ((∏ i, S i ^ (3 ^ n : ℕ)) ^ D) ^ (d + 1) = (R ^ D) ^ (3 ^ n : ℕ) := by
    rw [prod_pow, ← pow_mul, ← pow_mul, show 3 ^ n * (D * (d + 1)) = (d + 1) * D * 3 ^ n by ring,
      pow_mul, pow_mul]
  rw [he] at hl
  have hs' : ‖scale (Real.log (R + 1) * D) n‖ =
      (((R + 1) ^ D) ^ (3 ^ n : ℕ))⁻¹ := by
    rw [scale, Real.norm_eq_abs, abs_of_pos (by positivity), Real.exp_neg, mul_comm,
      Real.exp_nat_mul, Real.exp_log (by positivity), inv_pow]
  rw [hs'] at hn
  change B * mass a ^ d < (((R + 1) / R) ^ D) ^ (3 ^ n : ℕ) at hn'
  rw [div_pow, div_pow, lt_div_iff₀ (by positivity)] at hn'
  have hm0 : 0 ≤ mass a := sum_nonneg fun _ _ => abs_nonneg _
  apply (not_le_of_gt hn')
  calc
    _ = 1 * ((R + 1) ^ D) ^ (3 ^ n : ℕ) := by ring
    _ ≤ (‖evalBox X a n‖ * mass a ^ d * (R ^ D) ^ (3 ^ n : ℕ)) *
        ((R + 1) ^ D) ^ (3 ^ n : ℕ) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ B * (((R + 1) ^ D) ^ (3 ^ n : ℕ))⁻¹ * mass a ^ d * (R ^ D) ^ (3 ^ n : ℕ) *
        ((R + 1) ^ D) ^ (3 ^ n : ℕ) := by gcongr
    _ = _ := by field_simp

end Bound
end JSR.Multi
