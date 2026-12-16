import JSR.Runs

/-!
# Recovering the phase on a finite interval

A gap of two or four fixes the orientation of two successive blocks.
The exclusions on gaps propagate their common initial pair. The first
window supplies the left context needed to locate a change of bit.
-/

open JSR.Gap
namespace JSR.Path

theorem gapAt_two (x : Seq) (i : ℤ) :
    GapAt x i 2 ↔ Mark x i ∧ Mark x (i+2) ∧ ¬ Mark x (i+1) := by
  refine ⟨fun h => ⟨h.2.1, h.2.2.1, h.2.2.2 1 (by decide) (by decide)⟩, ?_⟩
  rintro ⟨ha, hb, hc⟩
  exact ⟨by decide, ha, hb, fun j hj hj' => by rwa [show j = 1 by omega]⟩

theorem gapAt_three (x : Seq) (i : ℤ) :
    GapAt x i 3 ↔ Mark x i ∧ Mark x (i+3) ∧ ¬ Mark x (i+1) ∧ ¬ Mark x (i+2) := by
  refine ⟨fun h => ⟨h.2.1, h.2.2.1, h.2.2.2 1 (by decide) (by decide),
    h.2.2.2 2 (by decide) (by decide)⟩, ?_⟩
  rintro ⟨ha, hb, hc, hd⟩
  refine ⟨by decide, ha, hb, fun j hj hj' => ?_⟩
  rcases show j = 1 ∨ j = 2 by omega with rfl | rfl <;> assumption

theorem gapAt_four (x : Seq) (i : ℤ) :
    GapAt x i 4 ↔ Mark x i ∧ Mark x (i+4) ∧ ¬ Mark x (i+1) ∧
      ¬ Mark x (i+2) ∧ ¬ Mark x (i+3) := by
  refine ⟨fun h => ⟨h.2.1, h.2.2.1, h.2.2.2 1 (by decide) (by decide),
    h.2.2.2 2 (by decide) (by decide), h.2.2.2 3 (by decide) (by decide)⟩, ?_⟩
  rintro ⟨ha, hb, hc, hd, he⟩
  refine ⟨by decide, ha, hb, fun j hj hj' => ?_⟩
  rcases show j = 1 ∨ j = 2 ∨ j = 3 by omega with rfl | rfl | rfl <;> assumption

theorem bool_split (s b : Bool) : b = s ∨ b = !s := by cases s <;> cases b <;> simp

namespace GoodRun

variable {x : Seq} {a i : ℤ} {n : ℕ} (h : GoodRun x a n) (hn : 0 < n)

include h hn

theorem free {j : ℤ} (hi : a - 14 ≤ i) (hj : j < a + n) (hij : j - 14 ≤ i) :
    ¬ violation x i j := by
  intro hv
  let k := (j - a).toNat
  have hk : k < n := by unfold k; omega
  have hk' : a + k - 14 ≤ i := by unfold k; omega
  have hle : j ≤ a + k := by unfold k; omega
  apply h k hk
  refine ⟨i, hk', ?_⟩
  rcases hv with ⟨he, ht⟩ | ⟨he, ht⟩ | ⟨w, hw, he, ht⟩
  · exact .inl ⟨he.trans hle, ht⟩
  · exact .inr (.inl ⟨he.trans hle, ht⟩)
  · exact .inr (.inr ⟨w, hw, he.trans hle, ht⟩)

theorem tri (i : ℤ) (hi : a-14 ≤ i) (hi' : i+2 < a+n) : ¬ Triple x 1 i :=
  fun ht => free h hn hi hi' (by omega) (.inl ⟨le_rfl, ht⟩)

theorem alt (i : ℤ) (hi : a-14 ≤ i) (hi' : i+4 < a+n) : ¬ Alternating x i :=
  fun ht => free h hn hi hi' (by omega) (.inr (.inl ⟨le_rfl, ht⟩))

theorem gap (i : ℤ) (w : List ℤ) (hw : w ∈ forbidden)
    (hi : a-14 ≤ i) (hi' : i+w.sum+1 < a+n) : ¬ Occurs x w i :=
  fun ht => free h hn hi hi' (by have := span_le hw; omega) (.inr (.inr ⟨w,hw,le_rfl,ht⟩))

theorem initial_change :
    ∃ i : ℤ, a - 12 ≤ i ∧ i ≤ a - 6 ∧ (GapAt x i 2 ∨ GapAt x i 4) := by
  have mark : ∃ j, a - 12 ≤ j ∧ j ≤ a - 9 ∧ Mark x j := by
    have ha := alt h hn (a-12) (by omega) (by omega)
    by_contra! he
    exact ha ⟨he _ (by omega) (by omega), he _ (by omega) (by omega),
      he _ (by omega) (by omega), he _ (by omega) (by omega)⟩
  obtain ⟨j, hj, hj', hm⟩ := mark
  have g (i : ℤ) (hi : a - 12 ≤ i) (hi' : i ≤ a - 6) (hm : Mark x i) :
      (GapAt x i 2 ∨ GapAt x i 4) ∨ GapAt x i 3 := by
    have ha := alt h hn (i+1) (by omega) (by omega)
    have ht := tri h hn i (by omega) (by omega)
    rw [gapAt_two, gapAt_three, gapAt_four]
    unfold Triple at ht
    unfold Alternating at ha
    unfold Mark at *
    grind
  rcases g j hj (by omega) hm with h' | h'
  · exact ⟨j, hj, by omega, h'⟩
  rcases g (j+3) (by omega) (by omega) h'.2.2.1 with h'' | h''
  · exact ⟨j+3, by omega, by omega, h''⟩
  exact absurd ⟨h', h'', h''.2.2.1⟩ (gap h hn j [3,3] (by simp [forbidden])
    (by omega) (by simp; omega))

theorem seed :
    ∃ (i : ℤ) (s : Bool), a-14 ≤ i ∧ i+5 ≤ a ∧
      x i = s ∧ x (i+1) = !s ∧ x (i+3) = s ∧ x (i+4) = !s ∧ x (i+2) ≠ x (i+5) := by
  obtain ⟨j, hj, hj', hgap⟩ := initial_change h hn
  have ht := tri h hn (j-1) (by omega) (by omega)
  rcases hgap with h2 | h4
  · have h22 := gap h hn (j-2) [2,2] (by simp [forbidden]) (by omega) (by simp; omega)
    refine ⟨j-2, x j, by omega, by omega, ?_⟩
    simp only [Occurs, gapAt_two, Triple, Mark] at h22 h2 ht ⊢
    have h₁ := bool_split (x j) (x (j-1))
    have h₂ := bool_split (x j) (x (j-2))
    have h₃ := bool_split (x j) (x (j+2))
    grind
  · refine ⟨j-1, !x j, by omega, by omega, ?_⟩
    simp only [gapAt_four, Triple, Mark] at h4 ht ⊢
    have h₁ := bool_split (x j) (x (j-1))
    have h₂ := bool_split (x j) (x (j+2))
    have h₃ := bool_split (x j) (x (j+3))
    have h₄ := bool_split (x j) (x (j+4))
    grind

theorem propagate_two (hi : a-14 ≤ i) (hi' : i+7 < a+n) (s : Bool)
    (h₃ : x (i+3) = s)
    (h₄ : x (i+4) = !s) (h₂ : x (i+2) ≠ x (i+5)) :
    x (i+6) = s ∧ x (i+7) = !s := by
  have ht := tri h hn (i+4) (by omega) (by omega)
  have ht' := tri h hn (i+5) (by omega) (by omega)
  have ha := alt h hn (i+2) (by omega) (by omega)
  have hg := gap h hn (i+2) [2,2] (by simp [forbidden]) (by omega) (by simp; omega)
  simp only [Occurs, gapAt_two, Triple, Alternating, Mark] at ht ht' ha hg
  have h2 := bool_split s (x (i+2))
  have h5 := bool_split s (x (i+5))
  have h6 := bool_split s (x (i+6))
  have h7 := bool_split s (x (i+7))
  grind

theorem propagate_three (hi : a-14 ≤ i) (hi' : i+10 < a+n) (s : Bool)
    (h₂ : x (i+2) ≠ x (i+5)) (h₁ : x (i+1) = !s) (h₃ : x (i+3) = s)
    (h₄ : x (i+4) = !s) (h₆ : x (i+6) = s) (h₇ : x (i+7) = !s) :
    x (i+9) = s ∧ x (i+10) = !s := by
  have ht := tri h hn (i+7) (by omega) (by omega)
  have ht' := tri h hn (i+8) (by omega) (by omega)
  have ha := alt h hn (i+6) (by omega) (by omega)
  have ha' := alt h hn (i+5) (by omega) (by omega)
  have hg := gap h hn (i+2) [2,3,2] (by simp [forbidden]) (by omega) (by simp; omega)
  have hg' := gap h hn (i+1) [4,4] (by simp [forbidden]) (by omega) (by simp; omega)
  have hg'' := gap h hn (i+5) [2,2] (by simp [forbidden]) (by omega) (by simp; omega)
  simp only [Occurs, gapAt_two, gapAt_three, gapAt_four, Triple, Alternating, Mark]
    at ht ht' ha ha' hg hg' hg''
  have h2 := bool_split s (x (i+2))
  have h5 := bool_split s (x (i+5))
  have h8 := bool_split s (x (i+8))
  have h9 := bool_split s (x (i+9))
  have h10 := bool_split s (x (i+10))
  grind

theorem propagate_four (hi : a-14 ≤ i) (hi' : i+13 < a+n) (s : Bool)
    (h₁ : x (i+1) = !s) (h₃ : x (i+3) = s) (h₄ : x (i+4) = !s)
    (h₆ : x (i+6) = s) (h₇ : x (i+7) = !s)
    (h₉ : x (i+9) = s) (h₁₀ : x (i+10) = !s) :
    x (i+12) = s ∧ x (i+13) = !s := by
  have ht := tri h hn (i+11) (by omega) (by omega)
  have ht' := tri h hn (i+10) (by omega) (by omega)
  have ha := alt h hn (i+8) (by omega) (by omega)
  have ha' := alt h hn (i+9) (by omega) (by omega)
  have hg := gap h hn (i+8) [2,2] (by simp [forbidden]) (by omega) (by simp; omega)
  have h₄₄ := gap h hn (i+4) [4,4] (by simp [forbidden]) (by omega) (by simp; omega)
  have h₂₃₂ := gap h hn (i+5) [2,3,2] (by simp [forbidden]) (by omega) (by simp; omega)
  have h₃₃ := gap h hn (i+4) [3,3] (by simp [forbidden]) (by omega) (by simp; omega)
  have h₃₃' := gap h hn (i+2) [3,3] (by simp [forbidden]) (by omega) (by simp; omega)
  have h₄₃₄ := gap h hn (i+1) [4,3,4] (by simp [forbidden]) (by omega) (by simp; omega)
  simp only [Occurs, gapAt_two, gapAt_three, gapAt_four, Triple, Alternating, Mark]
    at ht ht' ha ha' hg h₄₄ h₂₃₂ h₃₃ h₃₃' h₄₃₄
  have h2 := bool_split s (x (i+2))
  have h5 := bool_split s (x (i+5))
  have h8 := bool_split s (x (i+8))
  have h11 := bool_split s (x (i+11))
  have h12 := bool_split s (x (i+12))
  have h13 := bool_split s (x (i+13))
  grind

theorem aligned :
    ∃ (u : ℕ) (s : Bool), u ≤ 2 ∧ ∀ k : ℤ, 0 ≤ k → a + u + 3*k + 1 < a+n →
      x (a + u + 3*k) = s ∧ x (a + u + 3*k + 1) = !s := by
  obtain ⟨b, s, hb, hb', h₀, h₁, h₃, h₄, h₂⟩ := seed h hn
  have step (m : ℕ) (hm : b + 3*m + 1 < a+n) :
      x (b + 3*m) = s ∧ x (b + 3*m + 1) = !s := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have h₆ := fun (h' : b + 7 < a+n) => propagate_two h hn hb h' s h₃ h₄ h₂
      rcases show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m by omega with
        rfl | rfl | rfl | rfl | hm'
      · simpa using And.intro h₀ h₁
      · grind
      · have := h₆ (by omega)
        grind
      · obtain ⟨ha', hb''⟩ := h₆ (by omega)
        have := propagate_three h hn hb (by omega) s h₂ h₁ h₃ h₄ ha' hb''
        grind
      · have h0 := ih (m-4) (by omega) (by omega)
        have h1 := ih (m-3) (by omega) (by omega)
        have h2 := ih (m-2) (by omega) (by omega)
        have h3 := ih (m-1) (by omega) (by omega)
        have := propagate_four h hn (i := b + 3*((m-4 : ℕ) : ℤ)) (by omega) (by omega) s
          h0.2 (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
        grind
  let u := ((b-a) % 3).toNat
  have hu : u ≤ 2 := by unfold u; omega
  refine ⟨u, s, hu, ?_⟩
  intro k hk hk'
  let m := ((a + u - b) / 3 + k).toNat
  have he : a + (u : ℤ) + 3*k = b + 3*m := by unfold m u; omega
  rw [he]
  exact step m (by omega)

end GoodRun
end JSR.Path
