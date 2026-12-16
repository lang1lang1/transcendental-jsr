import JSR.HighCounts

/-! # The allowed intervals between consecutive gaps of length two -/

namespace JSR.Gap

open Function

variable {x : Seq} {p : ℕ}

abbrev AllowedGaps (x : Seq) :=
  ∀ i, Mark x i →
    allowed (step x i) (step x (nextMark x i)) (step x (nextMark x (nextMark x i)))

lemma next_two {a b c d : ℤ} (ha : letterOK a) (hb : letterOK b)
    (hc : letterOK c) (hd : letterOK d)
    (habc : allowed a b c) (hbcd : allowed b c d) (hcd : ¬ (c = 3 ∧ d = 3)) :
    a = 2 ∨ b = 2 ∨ c = 2 ∨ d = 2 := by
  by_contra! he
  have ha' := ha.resolve_left he.1
  have hb' := hb.resolve_left he.2.1
  have hc' := hc.resolve_left he.2.2.1
  have hd' := hd.resolve_left he.2.2.2
  clear ha hb hc hd
  unfold allowed at *
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
    rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl <;> first
      | exact absurd habc (by decide)
      | exact absurd hbcd (by decide)
      | exact absurd hcd (by decide)

lemma double_four (h : Separated x) (ha : AllowedGaps x) {i : ℤ} (hi : Mark x i)
    (hi' : step x (nextMark x i) = 4) (hi'' : step x (nextMark x (nextMark x i)) = 4) :
    step x i = 2 ∧ step x (nextMark x (nextMark x (nextMark x i))) = 2 := by
  have hl := ha _ hi
  have hr := ha _ (h.next hi)
  have hm := step_mem x i
  have hn := step_mem x (nextMark x (nextMark x (nextMark x i)))
  rw [hi', hi''] at hl hr
  simp [allowed] at hl hr
  omega

theorem exists_two (hp : 0 < p) (hx : Periodic (pair x 1) (p : ℤ))
    (h1 : S x p 1 = 0) (h2 : S x p 2 = 0) (h3 : S x p 3 = 0)
    (h4 : S x p 4 = 0) (h5 : S x p 5 = 0) :
    ∃ i, Mark x i ∧ step x i = 2 := by
  have h := separated hp hx ⟨h1,h2⟩
  have ha : AllowedGaps x := fun _ hi => allowed_gaps hp hx h1 h2 h3 h4 h5 hi
  obtain ⟨i, hi⟩ := (gap_alphabet hp hx ⟨h1,h2⟩).1
  have hj := h.next hi
  have hk := h.next hj
  have hl := h.next hk
  have he := next_two (step_mem x _) (step_mem x _) (step_mem x _) (step_mem x _)
    (ha _ hi) (ha _ hj) (ha _ hk).2.1
  rcases he with e | e | e | e
  · exact ⟨_, hi, e⟩
  · exact ⟨_, hj, e⟩
  · exact ⟨_, hk, e⟩
  · exact ⟨_, hl, e⟩

theorem intervening_words (h : Separated x) (ha : AllowedGaps x)
    {i : ℤ} (hi : Mark x i) (hi' : step x i = 2) :
    Occurs x [2,4,2] i ∨ Occurs x [2,3,4,2] i ∨ Occurs x [2,4,3,2] i ∨
    Occurs x [2,3,4,3,2] i ∨ Occurs x [2,4,4,2] i := by
  let j := nextMark x i
  let k := nextMark x j
  let l := nextMark x k
  let m := nextMark x l
  have hj : Mark x j := h.next hi
  have hk : Mark x k := h.next hj
  have hl : Mark x l := h.next hk
  have hm : Mark x m := h.next hl
  have hi1 : allowed (step x i) (step x j) (step x k) := ha _ hi
  have hj1 : allowed (step x j) (step x k) (step x l) := ha _ hj
  have hk1 : allowed (step x k) (step x l) (step x m) := ha _ hk
  have hl1 : ¬ (step x l = 3 ∧ step x m = 3) := (ha _ hl).2.1
  have h3 : Occurs x [step x i, step x j, step x k] i :=
    ⟨h.gap i hi, h.gap j hj, h.gap k hk, hl⟩
  have h4 : Occurs x [step x i, step x j, step x k, step x l] i :=
    ⟨h.gap i hi, h.gap j hj, h.gap k hk, h.gap l hl, hm⟩
  have h5 : Occurs x [step x i, step x j, step x k, step x l, step x m] i :=
    ⟨h.gap i hi, h.gap j hj, h.gap k hk, h.gap l hl, h.gap m hm, h.next hm⟩
  rw [hi'] at hi1 h3 h4 h5
  have hj2 := step_mem x j
  have hk2 := step_mem x k
  have hl2 := step_mem x l
  have hm2 := step_mem x m
  rcases hj2 with a | a | a
  · exact (hi1.1 ⟨rfl, a⟩).elim
  · have b : step x k = 4 :=
      (hk2.resolve_left (fun e => hi1.2.2.1 ⟨rfl, a, e⟩)).resolve_left
        (fun e => hj1.2.1 ⟨a, e⟩)
    rcases hl2 with c | c | c
    · exact .inr (.inl (by rwa [a, b, c] at h4))
    · have d : step x m = 2 := by
        rw [b, c] at hk1
        rw [c] at hl1
        simp [allowed] at hk1 hl1
        omega
      exact .inr (.inr (.inr (.inl (by rwa [a,b,c,d] at h5))))
    · exact (hj1.2.2.2.2.1 ⟨a,b,c⟩).elim
  · rcases hk2 with b | b | b
    · exact .inl (by rwa [a,b] at h3)
    · have c : step x l = 2 := by
        rw [a,b] at hj1
        rw [b] at hk1
        simp [allowed] at hj1 hk1
        omega
      exact .inr (.inr (.inl (by rwa [a,b,c] at h4)))
    · have c : step x l = 2 := (double_four h ha hi a b).2
      exact .inr (.inr (.inr (.inr (by rwa [a,b,c] at h4))))

end JSR.Gap
