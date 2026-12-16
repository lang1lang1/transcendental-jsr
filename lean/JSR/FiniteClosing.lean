import JSR.Closing

/-!
# Closing an admissible finite interval

Only violations wholly inside the interval are excluded. Four pairs at
spacing three determine the next pair in either direction, so a seed in
the first fifteen sites fixes the phase up to both endpoints.
-/

open Function JSR.Gap
namespace JSR.Path

variable {x : Seq} {a i : ℤ} {n : ℕ}

private theorem GoodRun.propagate_left (h : GoodRun x a n) (hn : 0 < n)
    (hi : a-14 ≤ i) (hi' : i+13 < a+n) (s : Bool)
    (h₃ : x (i+3) = s) (h₄ : x (i+4) = !s) (h₆ : x (i+6) = s) (h₇ : x (i+7) = !s)
    (h₉ : x (i+9) = s) (h₁₀ : x (i+10) = !s) (h₁₂ : x (i+12) = s) :
    x i = s ∧ x (i+1) = !s := by
  have ht := h.tri hn i hi (by omega)
  have ht' := h.tri hn (i+1) (by omega) (by omega)
  have ha := h.alt hn (i+1) (by omega) (by omega)
  have ha' := h.alt hn i hi (by omega)
  have hg := h.gap hn i [2,2] (by simp [forbidden]) hi (by simp; omega)
  have h₄₄ := h.gap hn i [4,4] (by simp [forbidden]) hi (by simp; omega)
  have h₂₃₂ := h.gap hn i [2,3,2] (by simp [forbidden]) hi (by simp; omega)
  have h₃₃ := h.gap hn (i+2) [3,3] (by simp [forbidden]) (by omega) (by simp; omega)
  have h₃₃' := h.gap hn (i+4) [3,3] (by simp [forbidden]) (by omega) (by simp; omega)
  have h₄₃₄ := h.gap hn i [4,3,4] (by simp [forbidden]) hi (by simp; omega)
  simp only [Occurs, gapAt_two, gapAt_three, gapAt_four, Triple, Alternating, Mark]
    at ht ht' ha ha' hg h₄₄ h₂₃₂ h₃₃ h₃₃' h₄₃₄
  have h11 := bool_split s (x (i+11))
  have h8 := bool_split s (x (i+8))
  have h5 := bool_split s (x (i+5))
  have h2 := bool_split s (x (i+2))
  have h1 := bool_split s (x (i+1))
  have h0 := bool_split s (x i)
  grind

private theorem GoodRun.full_phase (hn : 24 ≤ n) (h : GoodRun x (a+14) (n-14)) :
    ∃ (u : ℕ) (s : Bool), u ≤ 2 ∧ ∀ j : ℤ, 0 ≤ j → a + u + 3*j + 1 < a+n →
      x (a + u + 3*j) = s ∧ x (a + u + 3*j + 1) = !s := by
  have hn' : 0 < n-14 := by omega
  obtain ⟨b, s, hb, hb', h₀, h₁, h₃, h₄, h₂⟩ := h.seed hn'
  obtain ⟨h₆,h₇⟩ := h.propagate_two hn' hb (by omega) s h₃ h₄ h₂
  obtain ⟨h₉,h₁₀⟩ := h.propagate_three hn' hb (by omega) s h₂ h₁ h₃ h₄ h₆ h₇
  let pair := fun i => x i = s ∧ x (i+1) = !s
  have window (j : ℤ) : ∀ t : ℤ, 0 ≤ t → t ≤ 3 → a ≤ b + 3*(j+t) →
      b + 3*(j+t) + 1 < a+n → pair (b + 3*(j+t)) := by
    induction j using Int.induction_on with
    | zero =>
      intro t ht ht' _ _
      unfold pair
      interval_cases t <;> grind
    | succ j ih =>
      intro t ht ht' hl hr
      by_cases h3 : t = 3
      · subst t
        have p0 := ih 0 (by decide) (by decide) (by omega) (by omega)
        have p1 := ih 1 (by decide) (by decide) (by omega) (by omega)
        have p2 := ih 2 (by decide) (by decide) (by omega) (by omega)
        have p3 := ih 3 (by decide) (by decide) (by omega) (by omega)
        unfold pair at p0 p1 p2 p3 ⊢
        have := h.propagate_four hn' (i := b + 3*j) (by omega) (by omega) s
          (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
        grind
      · rw [show (j : ℤ)+1+t = j+(t+1) by omega]
        exact ih (t+1) (by omega) (by omega) (by omega) (by omega)
    | pred j ih =>
      intro t ht ht' hl hr
      by_cases h0 : t = 0
      · subst t
        have p0 := ih 0 (by decide) (by decide) (by omega) (by omega)
        have p1 := ih 1 (by decide) (by decide) (by omega) (by omega)
        have p2 := ih 2 (by decide) (by decide) (by omega) (by omega)
        have p3 := ih 3 (by decide) (by decide) (by omega) (by omega)
        unfold pair at p0 p1 p2 p3 ⊢
        apply h.propagate_left hn' (by omega) (by omega) s <;> grind
      · rw [show -(j : ℤ)-1+t = -j+(t-1) by omega]
        exact ih (t-1) (by omega) (by omega) (by omega) (by omega)
  let u := ((b-a) % 3).toNat
  refine ⟨u, s, by unfold u; omega, fun j hj hj' => ?_⟩
  let m := (a + u - b) / 3 + j
  have he : a + (u : ℤ) + 3*j = b + 3*(m+0) := by unfold m u; omega
  rw [he]
  exact window m 0 (by decide) (by decide) (by omega) (by omega)

/-- A finite interval containing no complete violation can be closed after
discarding at most six sites and adding at most twelve. -/
theorem finite_closing (hn : 24 ≤ n) (h : ∀ i, a ≤ i → ¬ violation x i (a+n-1)) :
    ∃ (k u v : ℕ) (y : Seq) (q : ℕ), n = u+3*k+v ∧ u+v ≤ 6 ∧
      Periodic y (q : ℤ) ∧ Admissible y ∧ 3*k ≤ q ∧ q ≤ 3*k+12 ∧
      ∀ j : ℕ, j < 3*k → x (a+u+j) = y (a+u+j) := by
  have hg : GoodRun x (a+14) (n-14) := by
    rintro m hm ⟨i, hi, hv⟩
    apply h i (by omega)
    rcases hv with ⟨he, ht⟩ | ⟨he, ht⟩ | ⟨w, hw, he, ht⟩
    · exact .inl ⟨by omega, ht⟩
    · exact .inr (.inl ⟨by omega, ht⟩)
    · exact .inr (.inr ⟨w, hw, by omega, ht⟩)
  obtain ⟨u, s, hu, hp⟩ := hg.full_phase hn
  obtain ⟨k, v, y, q, he⟩ := hg.close_aligned hn (a := a) (by omega) (by omega) hu hp
  exact ⟨k, u, v, y, q, he⟩

end JSR.Path
