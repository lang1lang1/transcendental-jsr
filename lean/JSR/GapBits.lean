import JSR.Low
import JSR.Decimation

/-!
# Alternating gaps and reduction to period one third

At a marked edge one can recover the bit directly from the current gap and
its successor. An initial gap of three is resolved by looking one gap ahead.
-/

namespace JSR.Gap

open Function

variable {x : Seq} {p : ℕ}

/-- The length of the next gap on a marked site with gaps in `{2,3,4}`. -/
def step (x : Seq) (i : ℤ) : ℤ :=
  if x (i + 2) = x (i + 2 + 1) then 2 else
    if x (i + 3) = x (i + 3 + 1) then 3 else 4

def nextMark (x : Seq) (i : ℤ) : ℤ := i + step x i

lemma step_eq {i d : ℤ} (hd : GapAt x i d) (ha : d = 2 ∨ d = 3 ∨ d = 4) :
    step x i = d := by
  unfold GapAt Mark at hd
  unfold step
  rcases ha with rfl | rfl | rfl
  · simp [hd.2.2.1]
  · simp [hd.2.2.2 2 (by decide) (by decide), hd.2.2.1]
  · simp [hd.2.2.2 2 (by decide) (by decide), hd.2.2.2 3 (by decide) (by decide)]

/-- Exclude `22,33,44` and `232,434` at every mark. -/
structure Reduced (x : Seq) : Prop where
  gap : ∀ i, Mark x i → GapAt x i (step x i)
  distinct : ∀ i, Mark x i → step x i ≠ step x (nextMark x i)
  across : ∀ i, Mark x i → step x (nextMark x i) = 3 →
    step x i ≠ step x (nextMark x (nextMark x i))

theorem step_correct (hp : 0 < p) (h : Periodic (pair x 1) (p : ℤ))
    (h12 : S x p 1 = 0 ∧ S x p 2 = 0) (i : ℤ) (hi : Mark x i) :
    GapAt x i (step x i) := by
  obtain ⟨d, hd, ha⟩ := (gap_alphabet hp h h12).2 i hi
  rwa [step_eq hd ha]

lemma Reduced.next (h : Reduced x) {i : ℤ} (hi : Mark x i) : Mark x (nextMark x i) :=
  (h.gap i hi).2.2.1

lemma step_mem (x : Seq) (i : ℤ) : step x i = 2 ∨ step x i = 3 ∨ step x i = 4 := by
  unfold step
  split_ifs <;> simp

/-- This bit equals one if the next gap different from three is two. -/
def bit (x : Seq) (i : ℤ) : ℤ :=
  if step x i = 2 ∨ (step x i = 3 ∧ step x (nextMark x i) = 2) then 1 else 0

lemma bit_mem (x : Seq) (i : ℤ) : bit x i = 0 ∨ bit x i = 1 := by
  unfold bit
  split <;> simp

theorem gap_bits (h : Reduced x) {i : ℤ} (hi : Mark x i) :
    step x i = 3 + bit x (nextMark x i) - bit x i := by
  have h₁ := step_mem x i
  have h₂ := step_mem x (nextMark x i)
  have h₃ := step_mem x (nextMark x (nextMark x i))
  have h₁₂ := h.distinct i hi
  have h₂₃ := h.distinct _ (h.next hi)
  have h₁₃ := h.across i hi
  unfold bit
  split_ifs <;> omega

theorem bit_periodic (hx : Periodic x (p : ℤ)) : Periodic (bit x) (p : ℤ) := by
  have hs : Periodic (step x) (p : ℤ) := by
    intro i
    simp only [step, add_right_comm i (p : ℤ), add_right_comm (i + _) (p : ℤ), hx _]
  intro i
  simp only [bit, nextMark, hs i, add_right_comm i (p : ℤ), hs (i + _)]
  split_ifs with h <;> simp [h]

/-- The block origin for an edge, and the sign at the start of that block. -/
def origin (x : Seq) (i : ℤ) : ℤ := i - 1 - bit x i

def letter (x : Seq) (i : ℤ) : Bool :=
  if bit x i = 1 then x (i + 1) else !x (i + 1)

lemma origin_step (h : Reduced x) {i : ℤ} (hi : Mark x i) :
    origin x (nextMark x i) = origin x i + 3 := by
  have he := gap_bits h hi
  unfold origin nextMark at *
  omega

/-- Starting from a mark, each following block begins with the same opposite pair. -/
lemma next_pair (h : Reduced x) {i : ℤ} (hi : Mark x i) :
    letter x (nextMark x i) = letter x i ∧
    x (origin x i + 3) = letter x i ∧ x (origin x i + 3 + 1) = !letter x i := by
  have hd := h.gap i hi
  have he := gap_bits h hi
  have hn := h.next hi
  have ht (r : ℤ) (hr : 0 < r) (hr' : r < step x i) : x (i + r + 1) = !x (i + r) := by
    have hb := hd.2.2.2 _ hr hr'
    unfold Mark at hb
    cases a : x (i + r) <;> cases b : x (i + r + 1) <;> simp_all
  have h2 : x (i + 2) = !x (i + 1) := by
    simpa [show i + 1 + 1 = i + 2 by ring] using ht 1 (by decide) (by have := step_mem x i; omega)
  have h3 (hl : 2 < step x i) : x (i + 3) = x (i + 1) := by
    simpa [show i + 2 + 1 = i + 3 by ring, h2] using ht 2 (by decide) hl
  have h4 (hl : 3 < step x i) : x (i + 4) = !x (i + 1) := by
    simpa [show i + 3 + 1 = i + 4 by ring, h3 (by omega)] using ht 3 (by decide) hl
  unfold letter origin
  rw [← show x (nextMark x i) = x (nextMark x i + 1) from hn]
  have hb := bit_mem x (nextMark x i)
  rcases bit_mem x i with h0 | h1
  · rw [h0, show i - 1 - 0 + 3 = i + 2 by ring, show i + 2 + 1 = i + 3 by ring]
    rcases hb with b0 | b1
    · have eq : step x i = 3 := by omega
      rw [b0]
      simp [nextMark, eq, h2, h3 (by omega)]
    · have eq : step x i = 4 := by omega
      rw [b1]
      simp [nextMark, eq, h2, h3 (by omega), h4 (by omega)]
  · rw [h1, show i - 1 - 1 + 3 = i + 1 by ring, show i + 1 + 1 = i + 2 by ring]
    rcases hb with b0 | b1
    · have eq : step x i = 2 := by omega
      rw [b0]
      simp [nextMark, eq, h2]
    · have eq : step x i = 3 := by omega
      rw [b1]
      simp [nextMark, eq, h2, h3 (by omega)]

theorem mark_orbit (h : Reduced x) {i : ℤ} (hi : Mark x i) (k : ℕ) :
    Mark x ((nextMark x)^[k] i) ∧
    (nextMark x)^[k] i = origin x i + 3 * k + 1 + bit x ((nextMark x)^[k] i) ∧
    letter x ((nextMark x)^[k] i) = letter x i := by
  induction k with
  | zero => simp [hi, origin]; ring
  | succ k ih =>
      rw [iterate_succ_apply']
      refine ⟨h.next ih.1, ?_, (next_pair h ih.1).1.trans ih.2.2⟩
      have hstep := origin_step h ih.1
      have hpos := ih.2.1
      unfold origin at *
      omega

theorem fixed_pair_nat (h : Reduced x) {i : ℤ} (hi : Mark x i) (k : ℕ) (hk : 0 < k) :
    x (origin x i + 3 * k) = letter x i ∧ x (origin x i + 3 * k + 1) = !letter x i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨hm, hpos, hs⟩ := mark_orbit h hi j
  have he : origin x ((nextMark x)^[j] i) + 3 = origin x i + 3 * (j.succ : ℤ) := by
    unfold origin at *
    omega
  simpa only [he, hs] using (next_pair h hm).2

theorem fixed_pair (h : Reduced x) {i : ℤ} (hi : Mark x i) (hp : 0 < p)
    (hx : Periodic x (p : ℤ)) (k : ℤ) :
    x (origin x i + 3 * k) = letter x i ∧ x (origin x i + 3 * k + 1) = !letter x i := by
  let n := (k % p + p).toNat
  have hr := Int.emod_nonneg k (show (p : ℤ) ≠ 0 by omega)
  have hn : 0 < n := by unfold n; omega
  have hn' : (n : ℤ) = k % p + p := by unfold n; omega
  have he (c : ℤ) : x (c + 3 * n) = x (c + 3 * k) := by
    rw [hn', Int.emod_def, show c + 3 * (k - ↑p * (k / ↑p) + ↑p) =
      c + 3 * k + (3 - 3 * (k / ↑p)) * ↑p by ring]
    simpa using hx.int_mul (3 - 3 * (k / ↑p)) (c + 3 * k)
  simpa only [add_right_comm (origin x i) _ (1 : ℤ), he] using fixed_pair_nat h hi n hn

lemma three_dvd (h : Reduced x) {i : ℤ} (hi : Mark x i) (hp : 0 < p)
    (hx : Periodic x (p : ℤ)) : 3 ∣ p := by
  have hs := fixed_pair h hi hp hx
  by_contra hc
  have ha := (hs 0).1
  have hb := (hs 0).2
  rcases show (p : ℤ) % 3 = 1 ∨ (p : ℤ) % 3 = 2 by omega with h1 | h2
  · have he := (hs (p / (3 : ℤ))).2
    rw [show origin x i + 3 * (p / (3 : ℤ)) + 1 = origin x i + 3 * 0 + p by omega,
      hx _, ha] at he
    simp at he
  · have he := (hs (p / (3 : ℤ) + 1)).1
    rw [show origin x i + 3 * (p / (3 : ℤ) + 1) = origin x i + 3 * 0 + 1 + p by omega,
      hx _, hb] at he
    simp at he

/-- A period with the five exclusions and at least one mark reduces to a shorter period. -/
theorem exists_expansion (h : Reduced x) (hm : ∃ i, Mark x i) (hp : 0 < p)
    (hx : Periodic x (p : ℤ)) :
    ∃ (k : ℕ) (u : ℤ) (s : Bool) (y : Seq), 0 < k ∧ p = 3 * k ∧
      Periodic y (k : ℤ) ∧ ∀ a, x (u + a) = Path.E s y a := by
  obtain ⟨i, hi⟩ := hm
  obtain ⟨k, hk⟩ := three_dvd h hi hp hx
  let u := origin x i
  let y : Seq := fun j => x (u + (3 * j + 2))
  refine ⟨k, u, letter x i, y, by omega, hk, ?_, ?_⟩
  · intro j
    unfold y
    rw [show u + (3 * (j + k) + 2) = u + (3 * j + 2) + p by omega, hx _]
  · intro a
    let j := a / 3
    have hs := fixed_pair h hi hp hx j
    rcases show a = 3 * j ∨ a = 3 * j + 1 ∨ a = 3 * j + 2 by unfold j; omega with ha | ha | ha
    · rw [ha, Path.E_zero]
      exact hs.1
    · rw [ha, Path.E_one, ← add_assoc]
      exact hs.2
    · rw [ha, Path.E_two]

end JSR.Gap
