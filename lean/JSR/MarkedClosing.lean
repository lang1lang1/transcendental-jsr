import JSR.MarkedClosingGaps
import JSR.AdmissibleExpansion

/-!
# Periodic extension from the first through the last marked edge

Close the reduced word on exactly the internal marks of the finite
interval. The lifted word agrees through the right endpoint of the last
marked edge even when that point belongs to the following block.
-/

open Function JSR.Gap Finset
namespace JSR.Path

namespace MarkedInterval

variable {x y : Seq} {L R k : ℤ} {m : ℤ → ℤ} {s : Bool}

/-- Choose the sign of the fixed pair to match the first mark. -/
def orientation (x : Seq) (m : ℤ → ℤ) : Bool :=
  if offset m 0 = 1 then x (m 0) else !x (m 0)

lemma first_free (x : Seq) (m : ℤ → ℤ) :
    freeLetter m (orientation x m) 0 = x (m 0) := by
  by_cases h : offset m 0 = 1 <;> simp [freeLetter, orientation, h]

lemma at_marker (s : Bool) (y : Seq) (i : ℤ) : E s y (marker s y i) = y i := by
  rcases bool_split s (y i) with he | he
  · rw [marker, ite_eq_left he, show 3*i+1+1 = 3*i+2 by omega, E_two]
  · rw [marker, ite_eq_right (by simp [he]), add_zero, E_one, he]

variable (h : MarkedInterval x L R k m)
include h

lemma marker_eq (he : ∀ i, 0 ≤ i → i < k → y i = freeLetter m s i)
    {i : ℤ} (hi : 0 ≤ i) (hi' : i < k) : marker s y i = -phase m + m i := by
  simp only [marker, he i hi hi', freeLetter_eq]
  have hb := h.offset_mem hi hi'
  split <;> unfold offset at * <;> omega

lemma same_marks (he : ∀ i, 0 ≤ i → i < k → y i = freeLetter m s i)
    {a : ℤ} (hl : m 0 ≤ a) (hr : a ≤ m (k-1)) :
    Mark x a ↔ Mark (shift (E s y) (-phase m)) a := by
  have ⟨hk,hl',_,_,hr'⟩ := h.ends
  have hm : Mark (shift (E s y) (-phase m)) a ↔ Mark (E s y) (-phase m + a) := by
    simp only [Mark, shift, add_assoc]
  rw [hm]
  constructor
  · intro ha
    obtain ⟨i, hi, hi', rfl⟩ := h.onto a (mem_internalMarks.mpr ⟨⟨by omega, by omega⟩, ha⟩)
    rw [← h.marker_eq he hi hi']
    exact marker_mark ..
  · intro ha
    obtain ⟨i, hi⟩ := mark_marker s y ha
    have hb := marker_bounds s y i
    have h₀ := marker_bounds s y 0
    have h₁ := marker_bounds s y (k-1)
    rw [h.marker_eq he le_rfl hk] at h₀
    rw [h.marker_eq he (by omega) (by omega)] at h₁
    have hi₀ : 0 ≤ i := by omega
    have hi₁ : i < k := by omega
    rw [h.marker_eq he hi₀ hi₁] at hi
    rw [show a = m i by omega]
    exact (mem_internalMarks.mp (h.mem i (by omega) (by omega))).2

lemma agree (he : ∀ i, 0 ≤ i → i < k → y i = freeLetter m (orientation x m) i)
    (a : ℤ) (hl : m 0 ≤ a) (hr : a ≤ m (k-1)+1) :
    x a = shift (E (orientation x m) y) (-phase m) a := by
  let z := shift (E (orientation x m) y) (-phase m)
  have aux (n : ℕ) (hn : m 0 + n ≤ m (k-1) + 1) : x (m 0 + n) = z (m 0 + n) := by
    induction n with
    | zero =>
      have hk := h.ends.1
      simp only [Nat.cast_zero, add_zero, z, shift]
      rw [← h.marker_eq he le_rfl hk, at_marker, he 0 le_rfl hk, first_free]
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc] at hn ⊢
      have hm : Mark x (m 0 + n) ↔ Mark z (m 0 + n) := h.same_marks he (by omega) (by omega)
      rw [Mark, Mark, ih (by omega)] at hm
      have unique : ∀ a b c : Bool, (a = b ↔ a = c) → b = c := by decide
      exact unique _ _ _ hm
  have hxy := aux (a - m 0).toNat (by omega)
  rwa [show m 0 + ((a - m 0).toNat : ℤ) = a by omega] at hxy

/-- The period is three times that of the reduced extension. -/
theorem close :
    ∃ (y : Seq) (q : ℕ), k ≤ q ∧ (q : ℤ) ≤ k+4 ∧ Periodic y (q : ℤ) ∧
      (∀ i, ¬ Triple y 1 i ∧ ¬ Alternating y i) ∧
      (∀ i, 0 ≤ i → i < k → y i = freeLetter m (orientation x m) i) ∧
      let z := shift (E (orientation x m) y) (-phase m)
      Periodic z (3 * (q : ℤ)) ∧ Admissible z ∧
      ∀ a, m 0 ≤ a → a ≤ m (k-1)+1 → x a = z a := by
  let s := orientation x m
  obtain ⟨y,q,hq,hq',hp,hc,he⟩ := (h.clean s).join h.five
  have ha := admissible_E s (fun i => (hc i).1) (fun i => (hc i).2)
  refine ⟨y,q,hq,hq',hp,hc,he,?_,?_,h.agree he⟩
  · have hp' : Periodic (E s y) (3 * (q : ℤ)) := by simpa using periodic_E s hp
    intro i
    simp only [shift, ← add_assoc]
    exact hp' _
  · exact fun i hi => ha _ ((bad_shift _ _ _).mp hi)

/-- Length of the retained interval, including the two end signs. -/
theorem length_eq :
    m (k-1) + 2 - m 0 = 3*k - 1 + offset m (k-1) - offset m 0 ∧
    m (k-1) + 2 - m 0 ≤ 3*k ∧ 3*k + 12 ≤ m (k-1) + 2 - m 0 + 14 := by
  have hk := h.five
  have hl := h.offset_mem (i := 0) le_rfl (by omega)
  have hr := h.offset_mem (i := k-1) (by omega) (by omega)
  unfold offset at *
  omega

end MarkedInterval

/-- Equation (close) on the actual interval of internal marked edges.
The left and right cuts remove at most three positions each. -/
theorem marked_closing {x : Seq} {L R : ℤ} (hl : L + 23 ≤ R)
    (h : ∀ i, L ≤ i → ¬ violation x i R) :
    let k : ℤ := (internalMarks x L R).card
    ∃ (m : ℤ → ℤ) (z : Seq) (p : ℕ),
      MarkedInterval x L R k m ∧ 5 ≤ k ∧
      L ≤ m 0 ∧ m 0 ≤ L+3 ∧ R-4 ≤ m (k-1) ∧ m (k-1) < R ∧
      Periodic z (p : ℤ) ∧ Admissible z ∧
      (∀ a, m 0 ≤ a → a ≤ m (k-1)+1 → x a = z a) ∧
      m (k-1)+2-m 0 ≤ 3*k ∧ 3*k ≤ p ∧ (p : ℤ) ≤ 3*k+12 ∧
      3*k+12 ≤ m (k-1)+2-m 0+14 := by
  obtain ⟨m, hm⟩ := MarkedInterval.enumerate hl h
  obtain ⟨_,h₀,h₁,h₂,h₃⟩ := hm.ends
  obtain ⟨y,q,hq,hq',_,_,_,hp,ha,he⟩ := hm.close
  obtain ⟨_,hleft,hright⟩ := hm.length_eq
  refine ⟨m,_,3*q,hm,hm.five,h₀,h₁,h₂,h₃,?_,ha,he,hleft,by omega,by omega,hright⟩
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hp

/-- Supply the interval-closing hypothesis of the period induction by
retaining precisely the interval from the first to the last marked edge. -/
theorem closing_from_marks : Closing := by
  intro x a n hn hg
  let R := a + (n : ℤ) - 1
  have hv : ∀ i, a ≤ i → ¬ violation x i R := by
    intro i hi h
    rcases h with ⟨ht,h₁⟩ | ⟨ht,h₂⟩ | ⟨w,hw,ht,h₃⟩
    · exact hg.tri (by omega) i (by omega) (by unfold R at ht; omega) h₁
    · exact hg.alt (by omega) i (by omega) (by unfold R at ht; omega) h₂
    · exact hg.gap (by omega) i w hw (by omega) (by unfold R at ht; omega) h₃
  obtain ⟨m,z,p,_,hk,h₀,h₁,h₂,h₃,hp,had,he,hl,hq,hq',hr⟩ :=
    marked_closing (by unfold R; omega) hv
  let k : ℤ := (internalMarks x a R).card
  have hR : R = a + n - 1 := rfl
  refine ⟨z,p,(m 0 - a).toNat,(m (k-1)+2-m 0).toNat,(R-m (k-1)-1).toNat,
    by omega,hp,had,?_,?_,?_,?_,?_⟩
  · unfold k; omega
  · unfold k; omega
  · unfold k; omega
  · unfold k; omega
  · intro j hj
    unfold k at hj
    exact he _ (by omega) (by omega)

/-- On a good run of at least 24 sites the new period is less than twice
the original one. Restricting the periodic sum costs at most 14 tails,
comparison on the common interval costs one, and the omitted sites cost
at most six more. -/
theorem long_run_bound_from_marks {x : Seq} {a : ℤ} {n p : ℕ} {t : ℝ}
    (ht : TailEstimate t)
    (hperiod : ∀ (y : Seq) (q : ℕ), 0 < q → q < 2*p → Periodic y (q : ℤ) →
      Admissible y → 0 ≤ ∑ i ∈ range q, rem t y i)
    (hl : 24 ≤ n) (hn : n < p) (hg : GoodRun x a n) :
    -(21 * tailBound t) ≤ intervalSum (rem t x) a n := by
  obtain ⟨y,q,u,m,v,hq,hy,ha,he,huv,hm,hmq,hxy⟩ := closing_from_marks x a n hl hg
  have hp := hperiod y q hq (by omega) hy ha
  rw [← sum_shift (periodic_rem hy t) (a+u)] at hp
  change 0 ≤ intervalSum (rem t y) (a+u) q at hp
  rw [show q = m + (q-m) by omega, intervalSum_add] at hp
  have h₁ := (abs_le.mp (abs_intervalSum (ht.1 y) (a+u+m) (q-m))).2
  have h₂ := (abs_le.mp (ht.2 x y (a+u) m hxy)).1
  have h₃ := (abs_le.mp (abs_intervalSum (ht.1 x) a u)).1
  have h₄ := (abs_le.mp (abs_intervalSum (ht.1 x) (a+((u+m : ℕ) : ℤ)) v)).1
  have hnum : ((q-m : ℕ) : ℝ) + u + v + 1 ≤ 21 := by
    exact_mod_cast (show q-m+u+v+1 ≤ 21 by omega)
  rw [he, intervalSum_add, intervalSum_add]
  linarith only [hp,h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_right hnum (tailBound_nonneg t)]

end JSR.Path

