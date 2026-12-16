import JSR.BaseDecimationSeries
import JSR.AdmissibleExpansion
import JSR.Classification

/-! # The case without a double four

The first five vanishings and the absence of a double four give a translated
threefold expansion. The expansion is recognized even from an edge period.
Alternating five-letter words of the shorter sequence correspond to the two
gap patterns 2424 and 4242. Decimation then supplies both high coefficients.
-/

noncomputable section
namespace JSR.Gap

open Function Finset
open scoped Classical

variable {x y : Seq} {p k : ℕ} {s : Bool} {u : ℤ}

/-- A reduced sequence with a mark cannot have a proper sign antiperiod.
The common sign at all aligned block starts is fixed by the edge period. -/
theorem Reduced.sign_period (hr : Reduced x) (hm : ∃ i, Mark x i) (hp : 0 < p)
    (hx : Periodic (pair x 1) (p : ℤ)) : Periodic x (p : ℤ) := by
  obtain ⟨i, hi⟩ := hm
  have h2 : Periodic x ((2*p : ℕ) : ℤ) := by
    intro j
    apply ((pair_one_iff x _ j).mp ?_).symm
    rw [Nat.cast_mul, Nat.cast_ofNat, two_mul, ← pair_chain, pair_shift_const hx,
      pair_shift_const hx (j + p), ← sq, pair_sq]
  have hp' : 0 < 2*p := by omega
  have h3 := three_dvd hr hi hp' h2
  have h := fixed_pair hr hi hp' h2
  have h₀ := (h 0).1
  have h₁ := (h ((p : ℤ) / 3)).1
  rw [mul_zero, add_zero] at h₀
  rw [show 3 * ((p : ℤ) / 3) = p by omega] at h₁
  have hz : pair x p (origin x i) = 1 := (pair_one_iff x _ _).mpr (h₀.trans h₁.symm)
  intro j
  exact ((pair_one_iff x _ j).mp
    ((pair_shift_const hx j).trans ((pair_shift_const hx _).symm.trans hz))).symm

/-- The low identities eliminate 22, 33, 232 and 434. -/
theorem reduced_without_double_four (hp : 0 < p) (hx : Periodic (pair x 1) (p : ℤ))
    (h1 : S x p 1 = 0) (h2 : S x p 2 = 0) (h3 : S x p 3 = 0)
    (h4 : S x p 4 = 0) (h5 : S x p 5 = 0) (h44 : gapCount x p [4,4] = 0) :
    Reduced x := by
  have hs := separated hp hx ⟨h1,h2⟩
  have hn := Path.gap_nonneg (p := p) hs
  have h434 : gapCount x p [4,3,4] = 0 := by
    rw [S_five hp hx h1 h2 h3 h4] at h5
    linarith only [h5, hn [4,3,4], hn [3,4,4], hn [4,4,3], hn [4,4,4]]
  have hzero (w : List ℤ) (hw : gapCount x p w = 0) {i : ℤ} (hi : Mark x i) :
      indicator x w i = 0 := by
    refine marked_zero hp hx (periodic_indicator hx w) ?_ hw hi
    intro j
    rcases indicator_mem x w j with h | h <;> simp [h]
  refine ⟨hs.gap, ?_, ?_⟩
  · intro i hi heq
    rcases step_mem x i with h | h | h
    · exact (quartic_zero hp hx h1 h2 h3 h4 hi).1 ⟨h,heq.symm.trans h⟩
    · exact (cubic_zero hp hx h1 h2 h3 hi).1 ⟨h,heq.symm.trans h⟩
    · have hw := hzero _ h44 hi
      simp [indicator, h, heq.symm.trans h] at hw
  · intro i hi hmid heq
    rcases step_mem x i with h | h | h
    · exact (quartic_zero hp hx h1 h2 h3 h4 hi).2 ⟨h,hmid,heq.symm.trans h⟩
    · exact (cubic_zero hp hx h1 h2 h3 hi).1 ⟨h,hmid⟩
    · have hw := hzero _ h434 hi
      simp [indicator, h, hmid, heq.symm.trans h] at hw

private lemma group_three (k : ℕ) (f : ℤ → ℚ) :
    block (3*k) f = block k (fun i => f (3*i) + f (3*i+1) + f (3*i+2)) := by
  unfold block
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    push_cast
    ring

private def hitAt (x : Seq) (w : List ℤ) (i : ℤ) : ℚ := if Occurs x w i then 1 else 0

/-- Each block contributes only at its unique marked edge. -/
private lemma marker_sum (s : Bool) (y : Seq) (w : List ℤ) (i : ℤ) :
    hitAt (Path.E s y) w (3*i) + hitAt (Path.E s y) w (3*i+1) +
      hitAt (Path.E s y) w (3*i+2) = hitAt (Path.E s y) w (Path.marker s y i) := by
  have hz (a : ℤ) (ha : 3*i ≤ a) (hb : a ≤ 3*i+2) (hne : a ≠ Path.marker s y i) :
      hitAt (Path.E s y) w a = 0 := by
    apply ite_eq_right
    intro ho
    obtain ⟨j, hj⟩ := Path.mark_marker s y (occurs_mark ho)
    have h := Path.marker_bounds s y j
    have he : j = i := by omega
    exact hne (he ▸ hj)
  have h := Path.marker_bounds s y i
  rw [hz (3*i) (by omega) (by omega) (by omega), zero_add]
  rcases show Path.marker s y i = 3*i+1 ∨ Path.marker s y i = 3*i+2 by omega with h | h
  · rw [hz (3*i+2) (by omega) (by omega) (by omega), add_zero, h]
  · rw [hz (3*i+1) (by omega) (by omega) (by omega), zero_add, h]

theorem expansion_gap_count (hx : Periodic x ((3*k : ℕ) : ℤ)) (hs : Separated x)
    (he : Path.shift x u = Path.E s y) (w : List ℤ) :
    gapCount x (3*k) w = count k (fun i => Occurs (Path.E s y) w (Path.marker s y i)) := by
  have hf : Periodic (hitAt x w) ((3*k : ℕ) : ℤ) := by
    intro i
    simp only [hitAt, Path.periodic_occurs hx w i]
  have h (i : ℤ) : hitAt x w (i+u) = hitAt (Path.E s y) w i := by
    simp only [hitAt, ← he, Path.occurs_shift, add_comm i u]
  rw [gapCount_spec hs w]
  change block (3*k) (hitAt x w) = _
  rw [← block_shift hf u, group_three]
  simp only [h, marker_sum]
  rfl

private lemma marker_alternating (s : Bool) (y : Seq) (i : ℤ) :
    hitAt (Path.E s y) [2,4,2,4] (Path.marker s y i) +
      hitAt (Path.E s y) [4,2,4,2] (Path.marker s y i) =
        if Alternating y i then 1 else 0 := by
  simp only [hitAt, Path.marker_occurs, Path.marker_two, Path.marker_four,
    show ∀ a, Occurs (Path.E s y) [] (Path.marker s y a) from Path.marker_mark s y]
  simp only [Alternating, Mark, show i+1+1 = i+2 by omega, show i+2+1 = i+3 by omega,
    show i+3+1 = i+4 by omega]
  have flip (a b : Bool) : a ≠ b → ((a = s) ↔ (b ≠ s)) := by
    cases s <;> cases a <;> cases b <;> decide
  have h₀ := flip (y i) (y (i+1))
  have h₁ := flip (y (i+1)) (y (i+2))
  have h₂ := flip (y (i+2)) (y (i+3))
  have h₃ := flip (y (i+3)) (y (i+4))
  split_ifs <;> grind

theorem expansion_alternating (hx : Periodic x ((3*k : ℕ) : ℤ)) (hs : Separated x)
    (he : Path.shift x u = Path.E s y) :
    gapCount x (3*k) [2,4,2,4] + gapCount x (3*k) [4,2,4,2] = count k (Alternating y) := by
  rw [expansion_gap_count hx hs he, expansion_gap_count hx hs he, count, count, ← block_add]
  exact congrArg (block k) (funext (marker_alternating s y))

/-- The base case for compression of double fours. -/
theorem high_without_double_four (hp : 0 < p) (hx : Periodic (pair x 1) (p : ℤ))
    (h1 : S x p 1 = 0) (h2 : S x p 2 = 0) (h3 : S x p 3 = 0)
    (h4 : S x p 4 = 0) (h5 : S x p 5 = 0) (h44 : gapCount x p [4,4] = 0) :
    S x p 6 = 4 * (gapCount x p [2,4,2,4] + gapCount x p [4,2,4,2]) ∧
    S x p 7 + 4 * S x p 6 = 0 := by
  have hr := reduced_without_double_four hp hx h1 h2 h3 h4 h5 h44
  have hm := (gap_alphabet hp hx ⟨h1,h2⟩).1
  have hper := hr.sign_period hm hp hx
  obtain ⟨k,u,s,y,hk,rfl,hy,he⟩ := exists_expansion hr hm hp hper
  have he' : Path.shift x u = Path.E s y := funext he
  obtain ⟨h₃,h₆,h₇⟩ := decimation_three_six_seven hper hy he'
  have h₁ := h₃.symm.trans h3
  have h₂ := S_two_alternating hk (periodic_edges hy) h₁
  rw [expansion_alternating hper (separated hp hx ⟨h1,h2⟩) he', h₆, h₇, h₁, h₂]
  constructor <;> ring

end JSR.Gap
