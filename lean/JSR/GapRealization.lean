import JSR.GapCut

/-! # Realizing a compressed list of gaps

Prescribe equality or inequality independently at each integer edge.
A periodic prescription need not produce a sign period of the same length.
-/

namespace JSR.Gap
open Function
open scoped Classical

variable {x : Seq} {p : ℕ} {w : List ℤ} {i : ℤ}

theorem signs_of_marks (M : ℤ → Prop) : ∃ x : Seq, ∀ i, Mark x i ↔ M i := by
  let f (i : ℤ) (s : Bool) := if M i then s else !s
  let u : ℕ → Bool := Nat.rec true (fun n s => f n s)
  let v : ℕ → Bool := Nat.rec true (fun n s => f (-(n:ℤ)-1) s)
  let x : Seq := fun i => if 0 ≤ i then u i.toNat else v (-i).toNat
  have hu (n : ℕ) : x n = u n := by simp [x]
  have hv (n : ℕ) : x (-(n:ℤ)) = v n := by
    cases n with
    | zero => rfl
    | succ n => simp [x]; intro hn; omega
  have hf (i : ℤ) (b : Bool) : b = f i b ↔ M i := by
    by_cases h : M i <;> simp [f, h]
  refine ⟨x, fun i => ?_⟩
  by_cases hi : 0 ≤ i
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, by omega⟩
    rw [Mark, ← Nat.cast_succ, hu, hu]
    exact hf _ _
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = -(n:ℤ)-1 := ⟨(-i-1).toNat, by omega⟩
    rw [Mark, sub_add_cancel, show -(n:ℤ)-1 = -((n+1:ℕ):ℤ) by omega, hv, hv, eq_comm]
    rw [show -((n+1:ℕ):ℤ) = -(n:ℤ)-1 by omega]
    exact hf (-(n:ℤ)-1) (v n)

theorem edge_period_of_marks (hm : Periodic (Mark x) (p : ℤ)) :
    Periodic (pair x 1) (p : ℤ) := by
  intro i
  have h : pair x 1 (i+p) = 1 ↔ pair x 1 i = 1 := by
    rw [edge_one_iff, edge_one_iff, hm i]
  rcases sq_eq_one_iff.mp (pair_sq x 1 (i+p)) with h₁|h₁
  · exact h₁.trans (h.mp h₁).symm
  rcases sq_eq_one_iff.mp (pair_sq x 1 i) with h₂|h₂
  · have := h.mpr h₂
    norm_num [h₁] at this
  exact h₁.trans h₂.symm

def SmallGaps (w : List ℤ) : Prop := ∀ a ∈ w, 2 ≤ a ∧ a ≤ 4

lemma smallGaps_cons {a : ℤ} :
    SmallGaps (a::w) ↔ (2 ≤ a ∧ a ≤ 4) ∧ SmallGaps w := by simp [SmallGaps]

lemma SmallGaps.sum_nonneg (h : SmallGaps w) : 0 ≤ w.sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := smallGaps_cons.mp h
    exact add_nonneg (by omega : 0 ≤ a) (ih hw)

lemma Separated.smallGaps (h : Separated x) (hw : Occurs x w i) : SmallGaps w := by
  induction w generalizing i with
  | nil => simp [SmallGaps]
  | cons a w ih =>
    rw [Occurs] at hw
    have he := gap_unique (h.gap i hw.1.2.1) hw.1
    have := step_mem x i
    exact smallGaps_cons.mpr ⟨by omega, ih hw.2⟩

/-- All partial sums, including zero and the full sum. -/
def boundaryAt : List ℤ → ℤ → Prop
  | [], r => r = 0
  | a::v, r => r = 0 ∨ (a ≤ r ∧ boundaryAt v (r-a))

lemma boundary_zero (w : List ℤ) : boundaryAt w 0 := by
  cases w with
  | nil => rfl
  | cons a w => exact Or.inl rfl

lemma boundary_end (h : SmallGaps w) : boundaryAt w w.sum := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hw := (smallGaps_cons.mp h).2
    have := hw.sum_nonneg
    rw [List.sum_cons, boundaryAt, add_sub_cancel_left]
    exact Or.inr ⟨by omega, ih hw⟩

private lemma read_boundaries (h : SmallGaps w)
    (hm : ∀ r : ℤ, 0 ≤ r → r ≤ w.sum → (Mark x (i+r) ↔ boundaryAt w r)) :
    Occurs x w i := by
  induction w generalizing i with
  | nil => simpa only [Occurs, add_zero] using (hm 0 le_rfl le_rfl).mpr (boundary_zero [])
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := smallGaps_cons.mp h
    have := hw.sum_nonneg
    simp only [List.sum_cons, boundaryAt] at hm
    have ht : ∀ r : ℤ, 0 ≤ r → r ≤ w.sum → (Mark x (i+a+r) ↔ boundaryAt w r) := by
      intro r hr hr'
      rw [add_assoc, hm (a+r) (by omega) (by omega), add_sub_cancel_left]
      simp only [show a+r ≠ 0 by omega, show a ≤ a+r by omega, true_and, false_or]
    have ho := ih hw ht
    refine ⟨⟨by omega, ?_, occurs_mark ho, ?_⟩, ho⟩
    · simpa only [add_zero] using (hm 0 le_rfl (by omega)).mpr (Or.inl rfl)
    · intro r hr hr' h'
      rcases (hm r hr.le (by omega)).mp h' with h0|⟨h0,_⟩ <;> omega

private lemma restrictions (h : SmallGaps w) (hw : Occurs x w i) (r : ℤ)
    (hr : 0 ≤ r) (hr' : r < w.sum) :
    (Mark x (i+r) → ¬ Mark x (i+r+1)) ∧ ¬ Alternating x (i+r) := by
  induction w generalizing i r with
  | nil => simp at hr'; omega
  | cons a w ih =>
    obtain ⟨ha,h⟩ := smallGaps_cons.mp h
    rw [Occurs] at hw
    rw [List.sum_cons] at hr'
    by_cases hl : a ≤ r
    · simpa only [add_assoc, add_sub_cancel] using ih h hw.2 (r-a) (by omega) (by omega)
    obtain ⟨_,hi,hj,hno⟩ := hw.1
    by_cases hz : r = 0
    · subst r
      rw [add_zero]
      exact ⟨fun _ => hno 1 (by decide) (by omega), fun h' => h'.1 hi⟩
    refine ⟨fun h' => (hno r (by omega) (by omega) h').elim, ?_⟩
    rintro ⟨_,h1,h2,h3⟩
    rcases show i+a = i+r+1 ∨ i+a = i+r+2 ∨ i+a = i+r+3 by omega with e|e|e <;>
      rw [e] at hj <;> contradiction

/-- Every nonempty cyclic list on {2,3,4} is realized by a two-sided sign
sequence with the prescribed edge period. -/
theorem realize_gaps (hp : 0 < p) (h : SmallGaps w) (ht : w.sum = p) :
    ∃ x, GapCycle x p w := by
  obtain ⟨x,hx⟩ := signs_of_marks (fun i => boundaryAt w (i % p))
  have hm : Periodic (Mark x) (p : ℤ) := by
    intro i
    exact propext (by rw [hx, hx]; simp)
  have he := edge_period_of_marks hm
  have hw : Occurs x w 0 := by
    apply read_boundaries h
    intro r hr hr'
    rw [zero_add, hx]
    by_cases hf : r = w.sum
    · rw [hf, ht, Int.emod_self]
      exact iff_of_true (boundary_zero _) (ht ▸ boundary_end h)
    rw [Int.emod_eq_of_lt hr (by omega)]
  have hh (i : ℤ) : (Mark x i → ¬ Mark x (i+1)) ∧ ¬ Alternating x i := by
    have ht' : i % (p : ℤ) < w.sum := ht.symm ▸ Int.emod_lt_of_pos i (by omega : (0:ℤ) < p)
    have hu := restrictions h hw (i%p) (Int.emod_nonneg i (by omega)) ht'
    have aux (r : ℤ) : Mark x (i%p + r) = Mark x (i+r) := by
      rw [Int.emod_def, show i - (p:ℤ) * (i / p) + r = i + r + (-(i / p)) * p by ring]
      exact hm.int_mul _ _
    have h0 : Mark x (i%p) = Mark x i := by simpa using aux 0
    simpa only [zero_add, Alternating, aux, h0] using hu
  have hz := (S_one_two_zero_iff hp he).mpr ⟨fun i => (hh i).1, fun i => (hh i).2⟩
  exact ⟨x, hp, he, ht, ⟨0,hw⟩, separated hp he hz⟩

end JSR.Gap
