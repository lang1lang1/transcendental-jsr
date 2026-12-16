import JSR.Marked
import JSR.Taylor

/-! Fifteen-site windows, complete gap words and the reduction of a good period. -/

open Finset Function
open scoped Classical
noncomputable section
namespace JSR.Path

open JSR.Gap

/-- The seven forbidden words of successive gaps. -/
def forbidden : Finset (List ℤ) :=
  {[2,2], [3,3], [2,3,2], [4,3,4], [4,4], [2,4,2,4], [4,2,4,2]}

theorem span_le {w : List ℤ} (hw : w ∈ forbidden) : w.sum ≤ 13 := by
  simp [forbidden] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- A violation starting at a and ending at or before b, including both endpoint signs. -/
def violation (x : Seq) (a b : ℤ) : Prop :=
  (a + 2 ≤ b ∧ Triple x 1 a) ∨ (a + 4 ≤ b ∧ Alternating x a) ∨
  ∃ w ∈ forbidden, a + w.sum + 1 ≤ b ∧ Occurs x w a

def Bad (x : Seq) (i : ℤ) : Prop := ∃ a, i - 14 ≤ a ∧ violation x a i

def Admissible (x : Seq) : Prop := ∀ i, ¬ Bad x i

def cost (x : Seq) (i : ℤ) : ℝ := if Bad x i then 1 else 0

def delta (x : Seq) (p : ℕ) : ℝ := ∑ k ∈ range p, cost x k

theorem delta_card (x : Seq) (p : ℕ) :
    delta x p = ((range p).filter (fun i : ℕ => Bad x i)).card := by
  simp [delta, cost]

theorem delta_nonneg (x : Seq) (p : ℕ) : 0 ≤ delta x p := by
  rw [delta_card]
  positivity

def shift (x : Seq) (u : ℤ) : Seq := fun i => x (u + i)

variable {x : Seq} {p : ℕ} {t : ℝ}

theorem occurs_shift (x : Seq) (u a : ℤ) (w : List ℤ) :
    Occurs (shift x u) w a ↔ Occurs x w (u+a) := by
  induction w generalizing a with
  | nil => simp [Occurs, Mark, shift, add_assoc]
  | cons b w ih =>
    rw [Occurs, Occurs, ih]
    simp only [GapAt, Mark, shift, add_assoc]

theorem violation_shift (x : Seq) (u a b : ℤ) :
    violation (shift x u) a b ↔ violation x (u+a) (u+b) := by
  simp only [violation, occurs_shift, Triple, Alternating, Mark, shift, add_assoc,
    add_le_add_iff_left]

theorem bad_shift (x : Seq) (u i : ℤ) : Bad (shift x u) i ↔ Bad x (u+i) := by
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨u+a, by omega, (violation_shift x u a i).mp h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a-u, by omega, (violation_shift x u (a-u) i).mpr (by simpa using h)⟩

theorem periodic_cost (hx : Periodic x (p : ℤ)) : Periodic (cost x) (p : ℤ) := by
  have he : shift x p = x := funext fun i => by rw [shift, add_comm]; exact hx i
  intro i
  rw [add_comm, cost, cost, ← bad_shift, he]

theorem periodic_poly (hx : Periodic x (p : ℤ)) (t : ℝ) : Periodic (poly t x) (p : ℤ) := by
  intro i
  simp only [poly, periodic_localSeries (periodic_edges hx) i]

theorem periodic_rem (hx : Periodic x (p : ℤ)) (t : ℝ) : Periodic (rem t x) (p : ℤ) := by
  intro i
  simp only [rem, periodic_L hx t i, periodic_poly hx t i]

theorem sum_shift {f : ℤ → ℝ} (hf : Periodic f (p : ℤ)) (l : ℤ) :
    ∑ i ∈ range p, f (l+i) = ∑ i ∈ range p, f i := by
  have one (a : ℤ) : ∑ i ∈ range p, f (a + 1 + i) = ∑ i ∈ range p, f (a+i) := by
    have h := (sum_range_succ' (fun i : ℕ => f (a+i)) p).symm.trans
      (sum_range_succ (fun i : ℕ => f (a+i)) p)
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, add_zero, hf a,
      add_left_inj] at h
    simpa only [add_assoc, add_comm (1 : ℤ)] using h
  induction l using Int.induction_on with
  | zero => simp
  | succ n ih => exact (one n).trans ih
  | pred n ih =>
    have h := one (-(n : ℤ) - 1)
    rw [sub_add_cancel] at h
    exact h.symm.trans ih

theorem delta_zero_iff (hp : 0 < p) (hx : Periodic x (p : ℤ)) :
    delta x p = 0 ↔ Admissible x := by
  constructor
  · intro hd i hi
    have h := (sum_shift (periodic_cost hx) i).trans hd
    have hn (k : ℕ) (_ : k ∈ range p) : 0 ≤ cost x (i+k) := by
      unfold cost
      split <;> norm_num
    have := (sum_eq_zero_iff_of_nonneg hn).mp h 0 (mem_range.mpr hp)
    simp [cost, hi] at this
  · intro h
    simp [delta, cost, show ∀ i, ¬ Bad x i from h]

theorem admissible_iff (x : Seq) : Admissible x ↔
    (∀ i, ¬ Triple x 1 i) ∧ (∀ i, ¬ Alternating x i) ∧
      (∀ w ∈ forbidden, ∀ i, ¬ Occurs x w i) := by
  constructor
  · intro h
    exact ⟨fun i hi => h (i+2) ⟨i, by omega, .inl ⟨le_rfl, hi⟩⟩,
      fun i hi => h (i+4) ⟨i, by omega, .inr (.inl ⟨le_rfl, hi⟩)⟩,
      fun w hw i hi => h (i+w.sum+1) ⟨i, by have := span_le hw; omega,
        .inr (.inr ⟨w, hw, le_rfl, hi⟩)⟩⟩
  · rintro ⟨h₁, h₂, h₃⟩ i ⟨a, _, (⟨_, h⟩ | ⟨_, h⟩ | ⟨w, hw, _, h⟩)⟩
    · exact h₁ a h
    · exact h₂ a h
    · exact h₃ w hw a h

theorem admissible_reduced (hp : 0 < p) (hx : Periodic x (p : ℤ)) (h : Admissible x) :
    Reduced x ∧ ∃ i, Mark x i := by
  obtain ⟨ht, ha, hw⟩ := (admissible_iff x).mp h
  have he := periodic_edges hx
  have h₁₂ := (S_one_two_zero_iff hp he).mpr ⟨(no_adjacent_iff x).mp ht, ha⟩
  have hs := separated hp he h₁₂
  refine ⟨⟨hs.gap, ?_, ?_⟩, (gap_alphabet hp he h₁₂).1⟩
  · intro i hi heq
    have hm : [step x i, step x (nextMark x i)] ∈ forbidden := by
      rw [← heq]
      rcases step_mem x i with h | h | h <;> simp [h, forbidden]
    exact hw _ hm i ⟨hs.gap i hi, hs.gap _ (hs.next hi), hs.next (hs.next hi)⟩
  · intro i hi h3 heq
    have h23 : step x i ≠ 3 := by
      intro h2
      have hm : [step x i, step x (nextMark x i)] ∈ forbidden := by
        simp [h2, h3, forbidden]
      exact hw _ hm i ⟨hs.gap i hi, hs.gap _ (hs.next hi), hs.next (hs.next hi)⟩
    have hm : [step x i, step x (nextMark x i), step x (nextMark x (nextMark x i))] ∈
        forbidden := by
      rw [← heq, h3]
      rcases step_mem x i with h | h | h <;> simp_all [forbidden]
    exact hw _ hm i ⟨hs.gap i hi, hs.gap _ (hs.next hi), hs.gap _ (hs.next (hs.next hi)),
      hs.next (hs.next (hs.next hi))⟩

theorem L_shift (t : ℝ) (x : Seq) (u i : ℤ) : L t (shift x u) i = L t x (u+i) := by
  have h (j : ℤ) (n : ℕ) (a : ℤ) : history (shift x u) j n a = history x j n (u+a) := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => simp only [history, shift, ih, add_sub_assoc]
  have hg (v : ℝ) (j : ℤ) : g v (shift x u) j i = g v x j (u+i) := by
    unfold g xi
    congr 2
    funext n
    simp only [approxRatio, h]
  simp only [L, hg]

theorem D_shift (hx : Periodic x (p : ℤ)) (t : ℝ) (u : ℤ) :
    D t (shift x u) p = D t x p := by
  simp only [D, L_shift, sum_shift (periodic_L hx t)]

theorem reduce_good (hp : 0 < p) (hx : Periodic x (p : ℤ)) (h : Admissible x)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 5) :
    ∃ (y : Seq) (k : ℕ), 0 < k ∧ p = 3*k ∧ Periodic y (k : ℤ) ∧ D t x p = D (tau t) y k := by
  obtain ⟨hr, hm⟩ := admissible_reduced hp hx h
  obtain ⟨k,u,s,y,hk,rfl,hy,he⟩ := exists_expansion hr hm hp hx
  refine ⟨y,k,hk,rfl,hy,?_⟩
  rw [← D_shift hx t u, show shift x u = E s y from funext he, decimation s hy ht ht']

end JSR.Path
