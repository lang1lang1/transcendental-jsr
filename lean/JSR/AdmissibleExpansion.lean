import JSR.Windows

/-! # Recognizing admissible expansions by their marked edges -/

namespace JSR.Path

open JSR.Gap

/-- Exactly one marked edge starts in each block of the expanded sequence. -/
def marker (s : Bool) (y : Seq) (k : ℤ) := 3*k + 1 + if y k = s then 1 else 0

variable (s : Bool) (y : Seq) (k : ℤ)

theorem marker_bounds : 3*k + 1 ≤ marker s y k ∧ marker s y k ≤ 3*k + 2 := by
  unfold marker
  split <;> omega

theorem marker_mark : Mark (E s y) (marker s y k) := by
  by_cases h : y k = s
  · rw [Mark, marker, ite_eq_left h, show 3*k + 1 + 1 = 3*k + 2 by ring,
      show 3*k + 2 + 1 = 3*(k+1) by ring, E_two, E_zero, h]
  · rw [Mark, marker, ite_eq_right h, add_zero, show 3*k + 1 + 1 = 3*k + 2 by ring,
      E_one, E_two]
    cases s <;> cases he : y k <;> simp_all

theorem mark_marker {a : ℤ} (h : Mark (E s y) a) : ∃ k, a = marker s y k := by
  let k := a / 3
  refine ⟨k, ?_⟩
  unfold Mark at h
  rcases show a = 3*k ∨ a = 3*k+1 ∨ a = 3*k+2 by unfold k; omega with h₀ | h₁ | h₂
  · rw [h₀, E_zero, E_one] at h
    simp at h
  · rw [h₁, E_one, show 3*k+1+1 = 3*k+2 by ring, E_two] at h
    rw [h₁, marker, ← h]
    simp
  · rw [h₂, E_two, show 3*k+2+1 = 3*(k+1) by ring, E_zero] at h
    rw [h₂, marker, ite_eq_left h]
    ring

theorem marker_gap : GapAt (E s y) (marker s y k) (marker s y (k+1) - marker s y k) := by
  have h₀ := marker_bounds s y k
  have h₁ := marker_bounds s y (k+1)
  refine ⟨by omega, marker_mark .., by rw [add_sub_cancel]; exact marker_mark .., ?_⟩
  intro a ha ha' hm
  obtain ⟨m, he⟩ := mark_marker s y hm
  have h₂ := marker_bounds s y m
  rcases lt_trichotomy m k with h | h | h
  · omega
  · subst m; omega
  · by_cases h' : m = k+1
    · subst m; omega
    · omega

theorem marker_occurs (b : ℤ) (w : List ℤ) :
    Occurs (E s y) (b :: w) (marker s y k) ↔
    marker s y (k+1) - marker s y k = b ∧ Occurs (E s y) w (marker s y (k+1)) := by
  rw [Occurs]
  constructor
  · rintro ⟨h,hw⟩
    have he := gap_unique (marker_gap s y k) h
    rw [← he, add_sub_cancel] at hw
    exact ⟨he,hw⟩
  · rintro ⟨rfl,hw⟩
    exact ⟨marker_gap .., by rwa [add_sub_cancel]⟩

theorem marker_two :
    marker s y (k+1) - marker s y k = 2 ↔ y k = s ∧ y (k+1) ≠ s := by
  unfold marker
  split_ifs <;> grind

theorem marker_three :
    marker s y (k+1) - marker s y k = 3 ↔ y k = y (k+1) := by
  unfold marker
  cases s <;> cases y k <;> cases y (k+1) <;> simp <;> omega

theorem marker_four :
    marker s y (k+1) - marker s y k = 4 ↔ y k ≠ s ∧ y (k+1) = s := by
  unfold marker
  split_ifs <;> grind

variable {y}

theorem admissible_E (ht : ∀ i, ¬ Triple y 1 i) (ha : ∀ i, ¬ Alternating y i) :
    Admissible (E s y) := by
  rw [admissible_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i h
    obtain ⟨k,rfl⟩ := mark_marker s y (show Mark _ _ from h.1)
    have h₀ := marker_bounds s y k
    have h₁ := marker_bounds s y (k+1)
    exact (marker_gap s y k).2.2.2 1 (by decide) (by omega) h.2
  · intro i h
    have hb := marker_bounds s y ((i+1)/3)
    have hm := marker_mark s y ((i+1)/3)
    unfold Alternating at h
    grind
  · intro w hw a ho
    have hm : Mark (E s y) a := by
      cases w with
      | nil => exact ho
      | cons d w => exact ho.1.2.1
    obtain ⟨k,rfl⟩ := mark_marker s y hm
    have h₁ := ht k
    have h₂ := ha k
    unfold Triple at h₁
    simp only [Alternating, Mark] at h₂
    simp [forbidden] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [marker_occurs, marker_two, marker_three, marker_four] at ho <;> grind

end JSR.Path
