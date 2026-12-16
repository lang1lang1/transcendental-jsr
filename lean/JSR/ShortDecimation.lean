import JSR.BaseDecimationSeries
import JSR.ShortPeriods

/-! # The two-gap cycle by exact decimation -/

namespace JSR.Gap
open Function

/-- After shifting the first position by one, 24 is the expansion of
the alternating sequence of period two. -/
theorem word24_expansion :
    Path.shift word24 1 = Path.E true (fun i => decide (i % 2 = 1)) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [Path.shift, word24, Path.E, decide_eq_true_eq]
  split_ifs <;> simp <;> omega

theorem coeff_word24_decimation :
    S word24 6 1 = 0 ∧ S word24 6 2 = 0 ∧ S word24 6 3 = 0 ∧ S word24 6 4 = 0 ∧
    S word24 6 5 = 0 ∧ S word24 6 6 = 8 ∧ S word24 6 7 = -32 := by
  let y : Seq := fun i => decide (i % 2 = 1)
  have hy : Periodic y ((2:ℕ):ℤ) := by intro i; simp [y]
  have h12 : S word24 6 1 = 0 ∧ S word24 6 2 = 0 := by
    rw [S_one (periodic_edges periodic_word24), S_two (periodic_edges periodic_word24)]
    decide +kernel
  have hy12 : S y 2 1 = 0 ∧ S y 2 2 = 8 := by
    rw [S_one (periodic_edges hy), S_two (periodic_edges hy)]
    unfold y
    decide +kernel
  obtain ⟨h3,h6,h7⟩ := decimation_three_six_seven periodic_word24 hy word24_expansion
  have hd := decimation_coeff periodic_word24 hy word24_expansion
  have h4 : S word24 6 4 = -2 * S y 2 1 := by
    rw [hd 4]
    simp only [subst_T_four, S, block_smul]
  have h5 : S word24 6 5 = 3 * S y 2 1 := by
    rw [hd 5]
    simp only [subst_T_five, S, block_smul]
  norm_num [h12.1,h12.2,h3,h4,h5,h6,h7,hy12.1,hy12.2]

end JSR.Gap
