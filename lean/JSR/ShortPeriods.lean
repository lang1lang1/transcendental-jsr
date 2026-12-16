import JSR.HighCoeff

/-!
# The one-two periods 24 and 244

The two witnesses begin with a positive sign. Their marked edges have
periods six and ten, respectively. All seven coefficients are evaluated
through the unrestricted correlation formulae for the matching series.
-/

namespace JSR.Gap

open Function

def word24 (i : ℤ) : Bool := decide (i % 6 = 0 ∨ i % 6 = 1 ∨ i % 6 = 4)

def word244 (i : ℤ) : Bool :=
  decide ((i % 10 = 0 ∨ i % 10 = 1 ∨ i % 10 = 4 ∨ i % 10 = 6 ∨
    i % 10 = 7 ∨ i % 10 = 9) ↔ i % 20 < 10)

theorem periodic_word24 : Periodic word24 ((6 : ℕ) : ℤ) := by
  intro i
  norm_num [word24]

theorem word244_flip (i : ℤ) : word244 (i + 10) = !word244 i := by
  apply Bool.eq_iff_iff.mpr
  simp only [word244, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

theorem antiperiodic_word244 : Antiperiodic (fun i => sign ℚ (word244 i)) ((10 : ℕ) : ℤ) := by
  intro i
  change sign ℚ (word244 (i+10)) = _
  rw [word244_flip, sign_not]

theorem periodic_word244 : Periodic word244 ((20 : ℕ) : ℤ) := by
  intro i
  rw [show i + ((20 : ℕ) : ℤ) = i+10+10 by omega, word244_flip, word244_flip, Bool.not_not]

theorem mark_word24 (i : ℤ) : Mark word24 i ↔ i % 6 = 0 ∨ i % 6 = 2 := by
  rw [Mark, Bool.eq_iff_iff]
  simp only [word24, decide_eq_true_eq]
  omega

theorem mark_word244 (i : ℤ) : Mark word244 i ↔ i % 10 = 0 ∨ i % 10 = 2 ∨ i % 10 = 6 := by
  have hp := periodic_mark (antiperiodic_edges antiperiodic_word244)
  have h : Mark word244 i = Mark word244 (i % 10) := by
    rw [Int.emod_def, mul_comm (10 : ℤ)]
    simpa using (hp.int_mul (i / 10)).sub_eq i |>.symm
  rw [h]
  generalize he : i % 10 = k
  have hk : 0 ≤ k := by omega
  have hk' : k < 10 := by omega
  interval_cases k <;> simp [Mark, word244]

theorem gaps_word24 : Occurs word24 [2,4] 0 := by
  simp only [Occurs, GapAt, mark_word24]
  refine ⟨⟨by decide, by decide, by decide, ?_⟩, ⟨by decide, by decide, by decide, ?_⟩,
    by decide⟩ <;> intro a ha ha' <;> omega

theorem gaps_word244 : Occurs word244 [2,4,4] 0 := by
  simp only [Occurs, GapAt, mark_word244]
  refine ⟨⟨by decide, by decide, by decide, ?_⟩, ⟨by decide, by decide, by decide, ?_⟩,
    ⟨by decide, by decide, by decide, ?_⟩, by decide⟩ <;> intro a ha ha' <;> omega

theorem correlations_word244 :
    R word244 10 1 = -4 ∧ R word244 10 2 = -2 ∧ R word244 10 5 = 0 ∧
    R word244 10 7 = -4 ∧ R word244 10 10 = -10 ∧ R word244 10 14 = 6 := by
  decide +kernel

set_option maxHeartbeats 1600000 in
theorem coeff_word24 :
    S word24 6 1 = 0 ∧ S word24 6 2 = 0 ∧ S word24 6 3 = 0 ∧ S word24 6 4 = 0 ∧
    S word24 6 5 = 0 ∧ S word24 6 6 = 8 ∧ S word24 6 7 = -32 := by
  have h := periodic_edges periodic_word24
  rw [S_one h, S_two h, S_three_R h, S_four_R h, S_five_R h, S_six_R h, S_seven_R h]
  decide +kernel

set_option maxHeartbeats 1600000 in
theorem coeff_word244 :
    S word244 10 1 = 0 ∧ S word244 10 2 = 0 ∧ S word244 10 3 = 0 ∧ S word244 10 4 = 0 ∧
    S word244 10 5 = 0 ∧ S word244 10 6 = 0 ∧ S word244 10 7 = 8 := by
  have h := antiperiodic_edges antiperiodic_word244
  rw [S_one h, S_two h, S_three_R h, S_four_R h, S_five_R h, S_six_R h, S_seven_R h]
  decide +kernel

theorem word244_normalization (n : ℕ) : S word244 10 n = S word244 20 n / 2 :=
  S_antiperiodic antiperiodic_word244 n

theorem insert_word24 :
    S word244 10 6 - S word24 6 6 = -8 ∧
      (S word244 10 7 + 4 * S word244 10 6) - (S word24 6 7 + 4 * S word24 6 6) = 8 := by
  obtain ⟨_, _, _, _, _, ha, hb⟩ := coeff_word24
  obtain ⟨_, _, _, _, _, hc, hd⟩ := coeff_word244
  norm_num [ha, hb, hc, hd]

end JSR.Gap
