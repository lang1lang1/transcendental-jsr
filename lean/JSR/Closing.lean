import JSR.Join
import JSR.AdmissibleExpansion

/-!
# Closing a good run

Keep complete blocks of length three, reserving the next pair as right
context. This removes at most two sites at the start and at most four at
the end. The two exclusions on the free letters follow from the full gap
words `33`, `2424` and `4242`, including both endpoint edges.
-/

open Function JSR.Gap
namespace JSR.Path

namespace GoodRun

variable {x : Seq} {a i : ℤ} {n : ℕ} (h : GoodRun x a n) (hn : 0 < n)

include h hn

theorem free_triple (hi : a-14 ≤ i) (hi' : i+9 < a+n) (s : Bool)
    (h₁ : x (i+1) = !s) (h₃ : x (i+3) = s) (h₄ : x (i+4) = !s)
    (h₆ : x (i+6) = s) (h₇ : x (i+7) = !s) (h₉ : x (i+9) = s) :
    ¬ (x (i+2) = x (i+5) ∧ x (i+5) = x (i+8)) := by
  have hg := gap h hn (i+1) [3,3] (by simp [forbidden]) (by omega) (by simp; omega)
  have hg' := gap h hn (i+2) [3,3] (by simp [forbidden]) (by omega) (by simp; omega)
  have h₂ := bool_split s (x (i+2))
  simp only [Occurs, gapAt_three, Mark] at hg hg'
  rcases h₂ with h₂ | h₂ <;> grind (splits := 20)

theorem free_alternating (hi : a-14 ≤ i) (hi' : i+15 < a+n) (s : Bool)
    (h₁ : x (i+1) = !s) (h₃ : x (i+3) = s) (h₄ : x (i+4) = !s)
    (h₆ : x (i+6) = s) (h₇ : x (i+7) = !s) (h₉ : x (i+9) = s)
    (h₁₀ : x (i+10) = !s) (h₁₂ : x (i+12) = s) (h₁₃ : x (i+13) = !s)
    (h₁₅ : x (i+15) = s) :
    ¬ (x (i+2) ≠ x (i+5) ∧ x (i+5) ≠ x (i+8) ∧
      x (i+8) ≠ x (i+11) ∧ x (i+11) ≠ x (i+14)) := by
  have hg := gap h hn (i+1) [4,2,4,2] (by simp [forbidden]) (by omega) (by simp; omega)
  have hg' := gap h hn (i+2) [2,4,2,4] (by simp [forbidden]) (by omega) (by simp; omega)
  have h₂ := bool_split s (x (i+2))
  have h₅ := bool_split s (x (i+5))
  have h₈ := bool_split s (x (i+8))
  have h₁₁ := bool_split s (x (i+11))
  have h₁₄ := bool_split s (x (i+14))
  simp only [Occurs, gapAt_two, gapAt_four, Mark] at hg hg'
  rcases h₂ with h₂ | h₂ <;> grind (splits := 40)

theorem free_clean {b k : ℤ} (hb : a-14 ≤ b) (hk : b + 3*k + 1 < a+n)
    (s : Bool) (hp : ∀ j, 0 ≤ j → j ≤ k →
      x (b + 3*j) = s ∧ x (b + 3*j + 1) = !s) :
    Clean (fun j => x (b + 3*j + 2)) 0 k := by
  constructor
  · intro j hj hj'
    have h₀ := hp j hj (by omega)
    have h₁ := hp (j+1) (by omega) (by omega)
    have h₂ := hp (j+2) (by omega) (by omega)
    have h₃ := hp (j+3) (by omega) (by omega)
    have := free_triple h hn (i := b + 3*j) (by omega) (by omega) s h₀.2
      (by grind) (by grind) (by grind) (by grind) (by grind)
    unfold Triple
    grind
  · intro j hj hj'
    have h₀ := hp j hj (by omega)
    have h₁ := hp (j+1) (by omega) (by omega)
    have h₂ := hp (j+2) (by omega) (by omega)
    have h₃ := hp (j+3) (by omega) (by omega)
    have h₄ := hp (j+4) (by omega) (by omega)
    have h₅ := hp (j+5) (by omega) (by omega)
    have := free_alternating h hn (i := b + 3*j) (by omega) (by omega) s h₀.2
      (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      (by grind) (by grind)
    simp only [Alternating, Mark]
    grind

end GoodRun

theorem GoodRun.close_aligned {x : Seq} {d a : ℤ} {m n : ℕ}
    (h : GoodRun x d m) (hn : 24 ≤ n) (hl : d-14 ≤ a) (hr : a+n ≤ d+m)
    {u : ℕ} {s : Bool} (hu : u ≤ 2)
    (hp : ∀ j : ℤ, 0 ≤ j → a + u + 3*j + 1 < a+n →
      x (a + u + 3*j) = s ∧ x (a + u + 3*j + 1) = !s) :
    ∃ (k v : ℕ) (y : Seq) (q : ℕ), n = u+3*k+v ∧ u+v ≤ 6 ∧
      Periodic y (q : ℤ) ∧ Admissible y ∧ 3*k ≤ q ∧ q ≤ 3*k+12 ∧
      ∀ j : ℕ, j < 3*k → x (a+u+j) = y (a+u+j) := by
  let k := (n-u-2)/3
  have hk : 5 ≤ (k : ℤ) := by unfold k; omega
  have hk' : a + (u : ℤ) + 3*k + 1 < a+n := by unfold k; omega
  have hc := h.free_clean (by omega) (by omega) (hk'.trans_le hr) s
    (fun j hj hj' => hp j hj (by omega))
  obtain ⟨y, q, hq, hq', hy, hy', he⟩ := hc.join hk
  have had := admissible_E s (fun j => (hy' j).1) (fun j => (hy' j).2)
  let b := a + (u : ℤ)
  refine ⟨k, n-u-3*k, shift (E s y) (-b), 3*q, by unfold k; omega, by unfold k; omega,
    ?_, ?_, by omega, by omega, ?_⟩
  · intro j
    simp only [shift, ← add_assoc, periodic_E s hy _]
  · exact fun j hj => had _ ((bad_shift _ _ _).mp hj)
  · intro m hm
    rw [shift, show -b + (a + (u : ℤ) + ↑m) = m by unfold b; omega]
    let j : ℤ := (m : ℤ) / 3
    have hj : 0 ≤ j := by unfold j; omega
    have hj' : j < k := by unfold j; omega
    have hs := hp j hj (by omega)
    rcases show (m : ℤ) = 3*j ∨ (m : ℤ) = 3*j+1 ∨ (m : ℤ) = 3*j+2 by unfold j; omega with
      h0 | h1 | h2
    · rw [h0, E_zero, hs.1]
    · rw [h1, E_one, ← add_assoc, hs.2]
    · rw [h2, E_two, ← add_assoc, he j hj hj']

theorem closing : Closing := by
  intro x a n hn h
  obtain ⟨u, s, hu, hp⟩ := h.aligned (by omega)
  obtain ⟨k, v, y, q, he, huv, hy, had, hlo, hhi, hx⟩ :=
    h.close_aligned hn (a := a) (by omega) le_rfl hu hp
  exact ⟨y, q, u, 3*k, v, by omega, hy, had, he, huv, hlo, by omega, hx⟩

end JSR.Path
