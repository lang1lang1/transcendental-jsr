import JSR.MultiExpansionProducts
import JSR.MultiCount

/-!
# Grouping and uniqueness of exponential coefficients

Weights need not be distinct. Their fibers account for all possible
cancellations in the finite expansion. A nonzero coefficient with least
weight cannot be canceled by larger weights or by the truncation error.
-/

noncomputable section
open Asymptotics Filter Finset
open scoped Classical
namespace JSR.Multi

variable {ι : Type} [Fintype ι] {l : ι → ℝ} {X : ι → ℕ → ℂ} {c : ι → ℕ → ℕ → ℚ}
    {D N : ℕ} {a : Box ι D → ℤ} {B : ℝ}

private theorem group_by_weight (l : ι → ℝ) (c : ι → ℕ → ℕ → ℚ) (a : Box ι D → ℤ)
    (N n : ℕ) :
    (∑ m : Box ι N, (jetCoeff c a m : ℂ) * scale (wt l m) n) =
    ∑ w ∈ rates l N, (blockCoeff l c a N w : ℂ) * scale w n := by
  simp only [blockCoeff, Rat.cast_sum, sum_mul, apply_ite Rat.cast, Rat.cast_zero, ite_mul,
    zero_mul]
  rw [sum_comm (s := rates l N)]
  refine sum_congr rfl fun m _ => ?_
  have hm : wt l m ∈ rates l N := mem_image_of_mem _ (mem_univ m)
  rw [sum_ite_eq, ite_eq_left hm]

private theorem box_expansion (l : ι → ℝ) (c : ι → ℕ → ℕ → ℚ) (a : Box ι D → ℤ)
    (N n : ℕ) :
    (∑ e, (a e : ℂ) * ∏ i, truncJet (l i) (c i) (e i).val N n) =
    ∑ w ∈ rates l N, (blockCoeff l c a N w : ℂ) * scale w n := by
  rw [← group_by_weight]
  simp only [truncJet_product, mul_sum, jetCoeff, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, sum_mul,
    mul_assoc]
  rw [sum_comm]

theorem approx_expansion (hl : ∀ i, 0 < l i) (hj : ∀ i, Jet (l i) (X i) (c i))
    (hN : ∀ i, B < l i * N) (a : Box ι D → ℤ) :
    (fun n => evalBox X a n - ∑ w ∈ rates l N,
      (blockCoeff l c a N w : ℂ) * scale w n) =o[atTop] scale B := by
  simpa only [box_expansion] using approx_box hl hj hN a

theorem small_of_zero (hl : ∀ i, 0 < l i) (hj : ∀ i, Jet (l i) (X i) (c i))
    (hN : ∀ i, B < l i * N) (hz : ∀ w, blockCoeff l c a N w = 0) :
    evalBox X a =O[atTop] scale B := by
  simpa [hz] using (approx_expansion hl hj hN a).isBigO

private theorem dominant_term {u : ℝ} {z : ℂ} (hz : z ≠ 0)
    (h : (fun n => z * scale u n) =o[atTop] scale u) : False := by
  have hp := norm_pos_iff.mpr hz
  obtain ⟨n, hn⟩ := (h.def (by positivity : 0 < ‖z‖ / 2)).exists
  rw [norm_mul, Complex.norm_real] at hn
  have ht : 0 < ‖scale u n‖ := norm_pos_iff.mpr (scale_pos u n).ne'
  exact (not_le_of_gt (by linarith : ‖z‖ / 2 < ‖z‖)) (le_of_mul_le_mul_right hn ht)

private theorem unique_coeff {s : Finset ℝ} {b : ℝ → ℚ}
    (h : (fun n => ∑ w ∈ s, (b w : ℂ) * scale w n) =o[atTop] scale B)
    {v : ℝ} (hv : v ∈ s) (hv' : v ≤ B) : b v = 0 := by
  by_contra hn
  let t := s.filter fun w => b w ≠ 0
  have hvt : v ∈ t := mem_filter.mpr ⟨hv, hn⟩
  have ht : t.Nonempty := ⟨v, hvt⟩
  let u := t.min' ht
  obtain ⟨hu, hne⟩ := mem_filter.mp (show u ∈ t from min'_mem _ _)
  have hub : u ≤ B := (min'_le t v hvt).trans hv'
  have hr : (fun n => ∑ w ∈ s.erase u, (b w : ℂ) * scale w n) =o[atTop] scale u := by
    apply IsLittleO.fun_sum (A := fun w n => (b w : ℂ) * scale w n)
    intro w hw
    by_cases hz : b w = 0
    · simp [hz]
    have hw' := mem_erase.mp hw
    have hwt : w ∈ t := mem_filter.mpr ⟨hw'.2, hz⟩
    have hl : u < w := lt_of_le_of_ne (min'_le t w hwt) hw'.1.symm
    have hc : (fun n => (scale w n : ℂ)) =O[atTop] scale w :=
      isBigO_of_le atTop fun n => (Complex.norm_real _).le
    exact (hc.trans_isLittleO (scale_isLittleO hl)).const_mul_left _
  apply dominant_term (u := u) (z := (b u : ℂ)) (by exact_mod_cast hne)
  apply ((h.trans_isBigO (scale_isBigO hub)).sub hr).congr_left
  intro n
  exact sub_eq_of_eq_add' (sum_erase_add s (fun w => (b w : ℂ) * scale w n) hu).symm

theorem zero_of_small (hl : ∀ i, 0 < l i) (hj : ∀ i, Jet (l i) (X i) (c i))
    (hN : ∀ i, B < l i * N) (hz : ∀ᶠ n in atTop, evalBox X a n = 0) :
    ∀ w, w ≤ B → blockCoeff l c a N w = 0 := by
  have he : evalBox X a =o[atTop] scale B :=
    (isLittleO_zero _ _).congr' (EventuallyEq.symm hz) EventuallyEq.rfl
  have ht := (approx_expansion hl hj hN a).congr_of_sub.mp he
  intro w hw
  by_cases h : w ∈ rates l N
  · exact unique_coeff ht h hw
  · refine sum_eq_zero fun m _ => ite_eq_right fun hm => h ?_
    exact mem_image.mpr ⟨m, mem_univ _, hm⟩

end JSR.Multi
