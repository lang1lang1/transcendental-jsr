import JSR.Weights

/-!
# Integer weights of the two high rows

Clear denominators by six in the sixth row and by seven in the seventh row.
The finite sums on edge offsets remain valid across arbitrarily short periods.
-/

namespace JSR.Gap

open Function

def sixth (d : ℤ) (e : ℤ → ℤ) (j : ℕ) : ℤ :=
  let c := contribution d e j
  6 * c [0,1,2,3,4,5] + 60 * c [0,1,2,3] + 12 * c [0,2,3,4] + 12 * c [0,1,3,4] +
    170 * c [0,1] + 12 * c [0,1,2,4] + 96 * c [0,2] + 36 * c [0,3] + 58 * d

def seventh (d : ℤ) (e : ℤ → ℤ) (j : ℕ) : ℤ :=
  let c := contribution d e j
  687 * c [0] + 7 * c [0,1,2,3,4,5,6] + 91 * c [0,1,2,3,4] + 14 * c [0,2,3,4,5] +
    14 * c [0,1,3,4,5] + 399 * c [0,1,2] + 14 * c [0,1,2,4,5] + 182 * c [0,2,3] +
    42 * c [0,3,4] + 14 * c [0,1,2,3,5] + 182 * c [0,1,3] + 28 * c [0,2,4] + 42 * c [0,1,4]

def firstT (d : ℤ) (e : ℤ → ℤ) : ℤ :=
  3 * d + 5 * contribution d e 1 [0] + 2 * contribution d e 5 [0] + contribution d e 7 [0]

def secondT (d : ℤ) (e : ℤ → ℤ) : ℤ :=
  5 * contribution d e 1 [0,1] + 2 * contribution d e 5 [0,1] + contribution d e 7 [0,1]

def weightSix (d : ℤ) (e : ℤ → ℤ) : ℤ :=
  2 * sixth d e 1 + sixth d e 2 + 14 * d - 24 * firstT d e + 6 * secondT d e

def weightSeven (d : ℤ) (e : ℤ → ℤ) : ℤ :=
  2 * seventh d e 1 + seventh d e 2 - 69 * d + 35 * firstT d e - 28 * secondT d e

variable {x : Seq} {p : ℕ}

lemma marked_contribution (hx : Periodic (pair x 1) (p : ℤ)) (h : Separated x)
    (j : ℕ) (w : List ℤ) :
    marked x p (fun i => (contribution (step x i) (edges x i) j w : ℚ)) =
      corr x p j w := (corr_weight hx h j w).symm

lemma marked_sixth (hx : Periodic (pair x 1) (p : ℤ)) (h : Separated x) (j : ℕ) :
    marked x p (fun i => (sixth (step x i) (edges x i) j : ℚ)) = 6 * G6 x p j := by
  simp only [sixth, Int.cast_add, Int.cast_mul, Int.cast_ofNat, marked_add, marked_mul,
    marked_step hx h, marked_contribution hx h, G6]
  ring

lemma marked_seventh (hx : Periodic (pair x 1) (p : ℤ)) (h : Separated x) (j : ℕ) :
    marked x p (fun i => (seventh (step x i) (edges x i) j : ℚ)) = 7 * G7 x p j := by
  simp only [seventh, Int.cast_add, Int.cast_mul, Int.cast_ofNat, marked_add, marked_mul,
    marked_contribution hx h, G7]
  ring

theorem rowSix_marked (hx : Periodic (pair x 1) (p : ℤ)) (h : Separated x) :
    marked x p (fun i => (weightSix (step x i) (edges x i) : ℚ)) = 6 * rowSix x p := by
  simp only [weightSix, firstT, secondT, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sub,
    marked_add, marked_mul, marked_sub, marked_step hx h, marked_contribution hx h,
    marked_sixth hx h, rowSix]
  norm_num
  ring

theorem rowSeven_marked (hx : Periodic (pair x 1) (p : ℤ)) (h : Separated x) :
    marked x p (fun i => (weightSeven (step x i) (edges x i) : ℚ)) = 7 * rowSeven x p := by
  simp only [weightSeven, firstT, secondT, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sub,
    marked_add, marked_mul, marked_sub, marked_step hx h, marked_contribution hx h,
    marked_seventh hx h, rowSeven]
  norm_num
  ring

set_option maxHeartbeats 600000 in
lemma local_high (d : ℤ) {e e' : ℤ → ℤ} (he : ∀ r : ℤ, 0 < r → r ≤ 13 → e r = e' r) :
    weightSix d e = weightSix d e' ∧ weightSeven d e = weightSeven d e' := by
  have hw (j : ℕ) (w : List ℤ) (h : fits (offsets j w)) :
      contribution d e j w = contribution d e' j w :=
    weight_local d he _ h
  simp only [weightSix, weightSeven, sixth, seventh, firstT, secondT]
  constructor <;> congr 1 <;> repeat'
    first | exact hw _ _ (by decide) | congr 1

end JSR.Gap
