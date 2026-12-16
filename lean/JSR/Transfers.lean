import JSR.HighRows

/-!
# Contributions of four successive gaps

The last visible edge is thirteen sites after the selected mark. Five gaps
have sum at least fourteen. The transfer at a triple is subtracted at the
next triple, so that its sum over a period vanishes.
-/

namespace JSR.Gap

abbrev letterOK (a : ℤ) := a = 2 ∨ a = 3 ∨ a = 4

abbrev allowed (a b c : ℤ) :=
  ¬ (a = 2 ∧ b = 2) ∧ ¬ (a = 3 ∧ b = 3) ∧ ¬ (a = 2 ∧ b = 3 ∧ c = 2) ∧
  ¬ (a = 4 ∧ b = 3 ∧ c = 4) ∧ ¬ (a = 3 ∧ b = 4 ∧ c = 4) ∧
  ¬ (a = 4 ∧ b = 4 ∧ c = 3) ∧ ¬ (a = 4 ∧ b = 4 ∧ c = 4)

def modelEdge (a b c d r : ℤ) : ℤ :=
  if r = a ∨ r = a + b ∨ r = a + b + c ∨ r = a + b + c + d then 1 else -1

def transferSix (a b c : ℤ) : ℤ :=
  (if a = 2 then 0 else if a = 3 then (if b = 2 then -40 else -44)
    else if b = 2 then -64 else if b = 3 then -72 else -76) +
  (if c = 2 then 0 else if c = 3 then -8 else -12)

def transferQ (a b c : ℤ) : ℤ :=
  (if a = 2 then 0 else if a = 3 then (if b = 2 then -136 else -152)
    else if b = 2 then -228 else if b = 3 then -244 else -260) +
  (if c = 2 then 0 else if c = 3 then -4 else -8)

def localSix (a b c d : ℤ) : ℤ :=
  4 * ((if a = 2 ∧ b = 4 ∧ c = 2 ∧ d = 4 then 1 else 0) +
    (if a = 4 ∧ b = 2 ∧ c = 4 ∧ d = 2 then 1 else 0)) +
  (transferSix a b c - transferSix b c d)

def localQ (a b c d : ℤ) : ℤ :=
  8 * (if a = 4 ∧ b = 4 then 1 else 0) + (transferQ a b c - transferQ b c d)

set_option maxHeartbeats 1200000 in
lemma four_gap_algebra {a b c d : ℤ}
    (ha : letterOK a) (hb : letterOK b) (hc : letterOK c) (hd : letterOK d)
    (h : allowed a b c) (h' : allowed b c d)
    (h22 : ¬ (c = 2 ∧ d = 2)) (h33 : ¬ (c = 3 ∧ d = 3)) :
    weightSix a (modelEdge a b c d) = 6 * localSix a b c d ∧
    weightSeven a (modelEdge a b c d) = 7 * (localQ a b c d - 4 * localSix a b c d) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> first
    | exact absurd h (by decide)
    | rcases hd with rfl | rfl | rfl <;> first
      | exact absurd h' (by decide)
      | exact absurd h22 (by decide)
      | exact absurd h33 (by decide)
      | decide +kernel

end JSR.Gap
