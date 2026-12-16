import JSR.MultiExpansion
import JSR.MultiLeading

/-! # Exclusion of a minimal integer relation

Cancel exponential rates to high order. The height bound forces exact
vanishing along a tail. Expanding the same polynomial to arbitrary order
contradicts the surviving coefficient on the chosen face.
-/

namespace JSR.Multi

open Filter Finset
open scoped Classical

theorem impossible : Impossible := by
  intro ι inst l r X c k h hs hr hj hf
  obtain ⟨C,_,hC⟩ := hr
  obtain ⟨D,N,hD,hN,hcard⟩ := fewer_rates h k C
  obtain ⟨a,ha,hzero⟩ := cancel_rates l c hcard
  have hz := hC D hD a (small_of_zero h.1 hj hN hzero)
  obtain ⟨w,M,hw⟩ := survives h hs hj hf ha
  obtain ⟨b, _, hb⟩ := exists_min_image univ l ⟨k, mem_univ _⟩
  obtain ⟨L,hL⟩ := exists_nat_gt (w / l b)
  rw [div_lt_iff₀ (h.1 b), mul_comm] at hL
  have ht (i : ι) : w < l i * (↑(max M L) : ℝ) := by
    apply hL.trans_le
    exact mul_le_mul (hb i (mem_univ _)) (by exact_mod_cast le_max_right M L)
      (by positivity) (h.1 i).le
  exact hw _ (le_max_left M L) (zero_of_small h.1 hj ht hz w le_rfl)

end JSR.Multi
