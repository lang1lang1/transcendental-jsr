import JSR.Gaps
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Expanding products in mark coordinates

A nonempty word of positive gaps is represented by its total length `s` and
the set `w ⊆ Ioo 0 s` of proper nonzero partial sums. Thus a one-gap word has
`w = ∅`. Distinct offsets are retained even when congruent modulo the period.
-/

noncomputable section

namespace JSR.Gap

open Finset Function
open scoped Classical

variable {x : Seq} {p : ℕ}

def markVal (x : Seq) (i : ℤ) : ℚ := if Mark x i then 1 else 0

def innerMarks (x : Seq) (s i : ℤ) : Finset ℤ :=
  (Ioo 0 s).filter (fun r => Mark x (i + r))

def starts (x : Seq) (s : ℤ) (w : Finset ℤ) (i : ℤ) : Prop :=
  Mark x i ∧ Mark x (i + s) ∧ innerMarks x s i = w

def N (x : Seq) (p : ℕ) (s : ℤ) (w : Finset ℤ) : ℚ := count p (starts x s w)

def phase (A w : Finset ℤ) (a : ℤ) : ℚ :=
  (-1 : ℚ) ^ (w.filter (fun r => a + r ∈ A)).card

def H (A : Finset ℤ) (s : ℤ) (w : Finset ℤ) : ℚ :=
  4 * (-1 : ℚ) ^ A.card * ∑ a ∈ A with a + s ∈ A, phase A w a

lemma starts_empty (x : Seq) (s i : ℤ) (hs : 0 < s) :
    starts x s ∅ i ↔ GapAt x i s := by
  simp only [starts, innerMarks, GapAt, hs, true_and, filter_eq_empty_iff, mem_Ioo,
    and_imp]

lemma periodic_mark (h : Periodic (pair x 1) (p : ℤ)) : Periodic (Mark x) (p : ℤ) := by
  intro i
  rw [← edge_one_iff, ← edge_one_iff, h i]

lemma periodic_starts (h : Periodic (pair x 1) (p : ℤ)) (s : ℤ) (w : Finset ℤ) :
    Periodic (starts x s w) (p : ℤ) := by
  intro i
  simp only [starts, innerMarks, periodic_mark h i, add_right_comm i (p : ℤ),
    periodic_mark h (i + _)]

lemma block_sum {α : Type*} (p : ℕ) (s : Finset α) (f : α → ℤ → ℚ) :
    block p (fun i => ∑ a ∈ s, f a i) = ∑ a ∈ s, block p (f a) := by
  unfold block
  rw [sum_comm]

lemma markVal_eq (x : Seq) (i : ℤ) : pair x 1 i = -1 * (1 + -2 * markVal x i) := by
  by_cases h : Mark x i
  · rw [(edge_one_iff ..).mpr h, markVal, ite_eq_left h]
    norm_num
  · rw [(sq_eq_one_iff.mp (pair_sq x 1 i)).resolve_left (mt (edge_one_iff ..).mp h),
      markVal, ite_eq_right h]
    norm_num

lemma expand_ends (A : Finset ℤ) (f : ℤ → ℚ) :
    ∏ a ∈ A, (1 + f a) =
      1 + (∑ a ∈ A, f a) +
      ∑ a ∈ A, ∑ b ∈ A with a < b,
        f a * f b * ∏ c ∈ A with a < c ∧ c < b, (1 + f c) := by
  have rev : ∏ a ∈ A, (1 + f a) =
      1 + ∑ a ∈ A, f a * ∏ b ∈ A with a < b, (1 + f b) :=
    prod_one_add_ordered (ι := ℤᵒᵈ) A f
  rw [rev, add_assoc, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [prod_one_add_ordered, mul_add, mul_one, mul_sum]
  congr 1
  apply sum_congr rfl
  intro b _
  rw [filter_filter, mul_assoc]

lemma inner_prod (x : Seq) (A : Finset ℤ) (i a s : ℤ) :
    (∏ c ∈ A with a < c ∧ c < a + s, (1 + -2 * markVal x (i + c))) =
      phase A (innerMarks x s (i + a)) a := by
  let B := A.filter (fun c => a < c ∧ c < a + s)
  have hn : (B.filter (fun c => Mark x (i + c))).card =
      ((innerMarks x s (i + a)).filter (fun r => a + r ∈ A)).card := by
    apply card_bij (fun c _ => c - a)
    · intro c hc
      simp only [B, innerMarks, mem_filter, mem_Ioo] at hc ⊢
      rw [add_sub_cancel, add_assoc, add_sub_cancel]
      exact ⟨⟨⟨by omega, by omega⟩, hc.2⟩, hc.1.1⟩
    · intro c _ d _ he
      omega
    · intro r hr
      simp only [innerMarks, mem_filter, mem_Ioo] at hr
      refine ⟨a + r, ?_, by ring⟩
      simp only [B, mem_filter]
      rw [← add_assoc]
      exact ⟨⟨hr.2, by omega, by omega⟩, hr.1.2⟩
  rw [phase, ← hn, ← prod_const, prod_filter (fun c => Mark x (i + c))]
  apply prod_congr rfl
  intro c _
  by_cases h : Mark x (i + c) <;> norm_num [markVal, h]

lemma ends_at (x : Seq) (A : Finset ℤ) (i a s : ℤ) :
    -2 * markVal x (i + a) * (-2 * markVal x (i + (a + s))) *
        (∏ c ∈ A with a < c ∧ c < a + s, (1 + -2 * markVal x (i + c))) =
    ∑ w ∈ (Ioo 0 s).powerset,
      4 * phase A w a * (if starts x s w (i + a) then 1 else 0) := by
  rw [inner_prod, sum_eq_single (innerMarks x s (i + a))]
  · rw [← add_assoc]
    by_cases hl : Mark x (i + a) <;> by_cases hr : Mark x (i + a + s) <;>
      norm_num [markVal, starts, hl, hr]
  · intro w _ hw
    simp [starts, Ne.symm hw]
  · intro h
    exact (h (mem_powerset.mpr (filter_subset _ _))).elim

lemma block_ends_at (h : Periodic (pair x 1) (p : ℤ)) (A : Finset ℤ) (a s : ℤ) :
    block p (fun i =>
      -2 * markVal x (i + a) * (-2 * markVal x (i + (a + s))) *
        (∏ c ∈ A with a < c ∧ c < a + s, (1 + -2 * markVal x (i + c)))) =
    ∑ w ∈ (Ioo 0 s).powerset, 4 * phase A w a * N x p s w := by
  simp_rw [ends_at]
  rw [block_sum]
  apply sum_congr rfl
  intro w _
  rw [block_smul]
  have hp : Periodic (fun i => if starts x s w i then (1 : ℚ) else 0) (p : ℤ) :=
    (periodic_starts h s w).comp (fun t : Prop => if t then (1 : ℚ) else 0)
  rw [block_shift hp a]
  rfl

lemma sum_spans {A : Finset ℤ} {D : ℤ} (hD : ∀ a ∈ A, ∀ b ∈ A, b - a ≤ D)
    (f : ℤ → ℤ → ℚ) :
    (∑ a ∈ A, ∑ b ∈ A with a < b, f a b) =
      ∑ s ∈ Ioc 0 D, ∑ a ∈ A with a + s ∈ A, f a (a + s) := by
  simp_rw [sum_filter (fun a => a + _ ∈ A)]
  rw [sum_comm (s := Ioc 0 D)]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_filter]
  refine sum_bij (fun b _ => b - a) ?_ ?_ ?_ ?_
  · intro b hb
    obtain ⟨hb, hab⟩ := mem_filter.mp hb
    simp only [mem_filter, mem_Ioc, add_sub_cancel]
    exact ⟨⟨sub_pos.mpr hab, hD a ha b hb⟩, hb⟩
  · intro b _ c _ he
    omega
  · intro s hs
    simp only [mem_filter, mem_Ioc] at hs
    exact ⟨a + s, mem_filter.mpr ⟨hs.2, by omega⟩, by ring⟩
  · intro b _
    rw [add_sub_cancel]

lemma markVal_block (h : Periodic (pair x 1) (p : ℤ)) (a : ℤ) :
    block p (fun i => -2 * markVal x (i + a)) = -2 * count p (Mark x) := by
  have hp : Periodic (markVal x) (p : ℤ) :=
    (periodic_mark h).comp (fun t : Prop => if t then (1 : ℚ) else 0)
  rw [block_smul, block_shift hp a]
  rfl

/-- The gap expansion, including the empty support and periods shorter than the span.
Any upper bound `D` on the support diameter suffices. -/
theorem gap_sum (h : Periodic (pair x 1) (p : ℤ)) (A : Finset ℤ) (D : ℤ)
    (hD : ∀ a ∈ A, ∀ b ∈ A, b - a ≤ D) :
    block p (fun i => ∏ a ∈ A, pair x 1 (i + a)) =
    (-1 : ℚ) ^ A.card * (p - 2 * A.card * count p (Mark x)) +
      ∑ s ∈ Ioc 0 D, ∑ w ∈ (Ioo 0 s).powerset, H A s w * N x p s w := by
  simp_rw [markVal_eq, prod_mul_distrib, prod_const, expand_ends A, sum_spans hD]
  rw [block_smul, block_add, block_add, block_const, block_sum, block_sum]
  simp_rw [block_sum, markVal_block h, block_ends_at h, sum_const, nsmul_eq_mul]
  rw [mul_add]
  congr 1
  · ring
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [H, mul_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  ring

/-- No contribution is possible without two support sites the prescribed distance apart. -/
lemma H_zero {A : Finset ℤ} {s : ℤ} (hs : ∀ a ∈ A, a + s ∉ A) (w : Finset ℤ) :
    H A s w = 0 := by
  rw [H, filter_eq_empty_iff.mpr hs, sum_empty, mul_zero]

lemma H_interval {s b : ℤ} (hs : 0 < s) {w : Finset ℤ} (hw : w ⊆ Ioo 0 s) :
    H (Ico 0 b) s w = 4 * (-1 : ℚ) ^ (b.toNat + w.card) * (b - s).toNat := by
  have he : (Ico 0 b).filter (fun a => a + s ∈ Ico 0 b) = Ico 0 (b - s) := by
    ext a
    simp only [mem_filter, mem_Ico]
    omega
  have hf (a : ℤ) (ha : a ∈ Ico 0 (b - s)) : phase (Ico 0 b) w a = (-1) ^ w.card := by
    rw [phase, filter_true_of_mem]
    intro r hr
    have := mem_Ioo.mp (hw hr)
    have := mem_Ico.mp ha
    rw [mem_Ico]
    omega
  rw [H, he, sum_congr rfl hf, sum_const, nsmul_eq_mul, Int.card_Ico, Int.card_Ico,
    sub_zero, sub_zero, pow_add]
  ring

/-- Two signs telescope to the product on their edge support. -/
lemma pair_prod (x : Seq) (n : ℕ) (i : ℤ) :
    pair x n i = ∏ a ∈ Ico 0 (n : ℤ), pair x 1 (i + a) := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
      have hu : Ico 0 ((n : ℤ) + 1) = insert (n : ℤ) (Ico 0 (n : ℤ)) := by
        ext a
        simp only [mem_Ico, mem_insert]
        omega
      rw [Nat.cast_succ, hu, prod_insert (by simp), ← ih, mul_comm, pair_chain]

theorem R_gap_sum (h : Periodic (pair x 1) (p : ℤ)) (b : ℕ) :
    R x p b = (-1 : ℚ) ^ b * (p - 2 * b * count p (Mark x)) +
      ∑ s ∈ Ioc 0 ((b : ℤ) - 1), ∑ w ∈ (Ioo 0 s).powerset,
        4 * (-1 : ℚ) ^ (b + w.card) * ((b : ℤ) - s).toNat * N x p s w := by
  have hd : ∀ a ∈ Ico 0 (b : ℤ), ∀ c ∈ Ico 0 (b : ℤ), c - a ≤ (b : ℤ) - 1 := by
    simp only [mem_Ico]
    omega
  unfold R
  rw [show pair x b = fun i => ∏ a ∈ Ico 0 (b : ℤ), pair x 1 (i + a) by
    funext i; exact pair_prod x b i, gap_sum h _ _ hd]
  simp only [Int.card_Ico, sub_zero, Int.toNat_natCast]
  congr 1
  refine sum_congr rfl fun s hs => sum_congr rfl fun w hw => ?_
  rw [H_interval (mem_Ioc.mp hs).1 (mem_powerset.mp hw), Int.toNat_natCast]

end JSR.Gap
