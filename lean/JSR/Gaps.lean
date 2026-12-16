import JSR.Sign
import Mathlib.Algebra.Ring.Periodic
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formal logarithmic coefficients and marked edges

Both ends of a sampled edge are indexed in ℤ. This permits periods shorter than
a window and periods of the edges which are only antiperiods of the signs.
-/

noncomputable section

namespace JSR.Gap

open PowerSeries Finset Function

abbrev Seq := ℤ → Bool

/-- Correlation at one site, with the left endpoint first. -/
def pair (x : Seq) (j i : ℤ) : ℚ := sign ℚ (x i) * sign ℚ (x (i + j))

/-- The formal quotient on a path with `n` sampled edges ending at `i`. -/
def ratio (x : Seq) (j : ℤ) : ℕ → ℤ → PowerSeries ℚ
  | 0, _ => 1
  | n + 1, i => 1 - X * (C (pair x j (i - j)) * (ratio x j n (i - j))⁻¹)

/-- The logarithm at degree `n` uses exactly `n + 1` sampled signs. -/
def g (x : Seq) (j i : ℤ) : PowerSeries ℚ :=
  mk fun n => coeff n (logOf (ratio x j n i))

/-- Formal parameter map at the origin. -/
def T (t : PowerSeries ℚ) : PowerSeries ℚ := t ^ 3 * ((1 + t) ^ 2)⁻¹

/-- The series in (K), truncated separately at each degree. -/
def K : PowerSeries ℚ :=
  mk fun n => ∑ k ∈ range n,
    coeff n (logOf (1 + T^[k] X)) / (3 : ℚ) ^ (k + 1)

/-- The five path families, with the last three evaluated at `T X`. -/
def localSeries (x : Seq) (i : ℤ) : PowerSeries ℚ :=
  2 * (K - g x 1 i) + (K - g x 2 i) +
    (5 * (K - g x 1 i) + 2 * (K - g x 5 i) + (K - g x 7 i)).subst (T X)

/-- Sum over one specified period. -/
def block (p : ℕ) (f : ℤ → ℚ) : ℚ := ∑ i ∈ range p, f i

def R (x : Seq) (p : ℕ) (j : ℤ) : ℚ := block p (pair x j)

def S (x : Seq) (p n : ℕ) : ℚ :=
  block p fun i => coeff n (localSeries x i)

lemma coeff_subst_range {t : PowerSeries ℚ} (ht : constantCoeff t = 0)
    (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (f.subst t) = ∑ d ∈ range (n + 1), coeff d f * coeff n (t ^ d) := by
  rw [coeff_subst' (.of_constantCoeff_zero' ht)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  rintro d hd
  simp only [SetLike.mem_coe, mem_range]
  by_contra! h
  obtain ⟨a, ha⟩ := X_dvd_iff.mpr ht
  apply hd
  simp [ha, mul_pow, coeff_X_pow_mul', show ¬ d ≤ n by omega]

lemma coeff_two_mul (f g : PowerSeries ℚ) :
    coeff 2 (f * g) = constantCoeff f * coeff 2 g + coeff 1 f * coeff 1 g +
      coeff 2 f * constantCoeff g := by
  have h : antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by rfl
  rw [coeff_mul, h]
  simp [coeff_zero_eq_constantCoeff_apply, add_assoc]

lemma coeff_one_logOf {f : PowerSeries ℚ} (hf : constantCoeff f = 1) :
    coeff 1 (logOf f) = coeff 1 f := by
  rw [logOf_eq, coeff_subst_range (by simp [hf] : constantCoeff (f - 1) = 0)]
  norm_num [sum_range_succ, coeff_one]

lemma coeff_two_logOf {f : PowerSeries ℚ} (hf : constantCoeff f = 1) :
    coeff 2 (logOf f) = coeff 2 f - coeff 1 f ^ 2 / 2 := by
  rw [logOf_eq, coeff_subst_range (by simp [hf] : constantCoeff (f - 1) = 0)]
  norm_num [sum_range_succ, coeff_one, sq, coeff_two_mul, hf]
  ring

lemma coeff_one_inv {f : PowerSeries ℚ} (hf : constantCoeff f = 1) :
    coeff 1 (f⁻¹) = -coeff 1 f := by
  have h := congrArg (coeff 1) (PowerSeries.mul_inv_cancel f (by simp [hf]))
  simp only [coeff_one_mul, hf, constantCoeff_inv, inv_one, mul_one, coeff_one,
    one_ne_zero, ↓reduceIte] at h
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)

lemma ratio_const (x : Seq) (j : ℤ) (n : ℕ) (i : ℤ) :
    constantCoeff (ratio x j n i) = 1 := by
  cases n <;> simp [ratio]

lemma ratio_one (x : Seq) (j : ℤ) (n : ℕ) (i : ℤ) :
    coeff 1 (ratio x j (n + 1) i) = -pair x j (i - j) := by
  simp [ratio, coeff_one, constantCoeff_inv, ratio_const]

lemma pair_sq (x : Seq) (j i : ℤ) : pair x j i ^ 2 = 1 := by
  simp [pair, mul_pow]

lemma pair_chain (x : Seq) (j k i : ℤ) :
    pair x j i * pair x k (i + j) = pair x (j + k) i := by
  simp only [pair, add_assoc]
  rw [← mul_assoc, mul_assoc (sign ℚ (x i)), sign_mul_self, mul_one]

lemma g_one (x : Seq) (j i : ℤ) : coeff 1 (g x j i) = -pair x j (i - j) := by
  rw [g, coeff_mk, coeff_one_logOf (ratio_const ..), ratio_one]

lemma g_two (x : Seq) (j i : ℤ) :
    coeff 2 (g x j i) = -pair x (2 * j) (i - 2 * j) - 1 / 2 := by
  rw [g, coeff_mk, coeff_two_logOf (ratio_const ..), ratio_one, neg_sq, pair_sq]
  rw [ratio, map_sub, coeff_one, coeff_two_mul]
  simp only [constantCoeff_X, coeff_X, ↓reduceIte, zero_mul, one_mul, zero_add,
    coeff_C_mul, coeff_one_inv (ratio_const ..), ratio_one, neg_neg]
  have h := pair_chain x j j (i - j - j)
  rw [sub_add_cancel, ← two_mul, sub_sub, ← two_mul, mul_comm] at h
  norm_num [sub_sub, ← two_mul, h]

lemma T_const : constantCoeff (T X) = 0 := by simp [T]

lemma subst_T_low (f : PowerSeries ℚ) (n : ℕ) (hn : 0 < n) (hn' : n < 3) :
    coeff n (f.subst (T X)) = 0 := by
  rw [coeff_subst_range T_const]
  apply sum_eq_zero
  intro d _
  by_cases hd : d = 0
  · simp [hd, coeff_one, hn.ne']
  · simp only [T, mul_pow, ← pow_mul, coeff_X_pow_mul', ite_eq_right (show ¬ 3 * d ≤ n by omega),
      mul_zero]

lemma K_zero : constantCoeff K = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, K, coeff_mk]
  simp

lemma K_one : coeff 1 K = 1 / 3 := by
  rw [K, coeff_mk]
  norm_num [sum_range_succ]

lemma K_two : coeff 2 K = -1 / 6 := by
  rw [K, coeff_mk]
  have h : coeff 2 (logOf (1 + T X)) = 0 := by
    simp [logOf_eq, subst_T_low _ 2 (by decide) (by decide)]
  norm_num [sum_range_succ, h]

lemma local_one (x : Seq) (i : ℤ) :
    coeff 1 (localSeries x i) = 1 + 2 * pair x 1 (i - 1) + pair x 2 (i - 2) := by
  simp [localSeries, K_one, g_one, subst_T_low _ 1 (by decide) (by decide)]
  ring

lemma local_two (x : Seq) (i : ℤ) :
    coeff 2 (localSeries x i) = 1 + 2 * pair x 2 (i - 2) + pair x 4 (i - 4) := by
  norm_num [localSeries, K_two, g_two, subst_T_low _ 2 (by decide) (by decide)]
  ring


variable {x : Seq} {p : ℕ}

lemma block_shift_one {f : ℤ → ℚ} (h : Periodic f (p : ℤ)) :
    block p (fun i => f (i + 1)) = block p f := by
  have hs := (sum_range_succ' (fun i : ℕ => f i) p).symm.trans
    (sum_range_succ (fun i : ℕ => f i) p)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, h.eq, add_left_inj] at hs
  exact hs

lemma block_shift {f : ℤ → ℚ} (h : Periodic f (p : ℤ)) (k : ℤ) :
    block p (fun i => f (i + k)) = block p f := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
      have h' := block_shift_one (h.add_const k)
      simpa only [add_right_comm _ (1 : ℤ), add_assoc] using h'.trans ih
  | pred k ih =>
      have h' := block_shift_one (h.add_const (-(k : ℤ) - 1))
      simp only [add_assoc, show (1 : ℤ) + (-↑k - 1) = -↑k by ring] at h'
      exact h'.symm.trans ih

lemma block_double {f : ℤ → ℚ} (h : Periodic f (p : ℤ)) :
    block (2 * p) f = 2 * block p f := by
  unfold block
  rw [two_mul, sum_range_add, two_mul]
  simp [add_comm (p : ℤ), h _]

/-- Marked edges have value one. -/
def Mark (x : Seq) (i : ℤ) : Prop := x i = x (i + 1)

lemma pair_one_iff (x : Seq) (j i : ℤ) : pair x j i = 1 ↔ x i = x (i + j) := by
  unfold pair
  cases x i <;> cases x (i + j) <;> norm_num

lemma edge_one_iff (x : Seq) (i : ℤ) : pair x 1 i = 1 ↔ Mark x i := pair_one_iff x 1 i

lemma pair_sign (x : Seq) (j i : ℤ) :
    sign ℚ (x (i + j)) = pair x j i * sign ℚ (x i) := by
  rw [pair, mul_right_comm, sign_mul_self, one_mul]

lemma pair_shift (h : Periodic (pair x 1) (p : ℤ)) (i : ℤ) :
    pair x p (i + 1) = pair x p i := by
  have e := h i
  rw [pair, add_right_comm i (1 : ℤ), pair_sign x 1 i,
    pair_sign x 1 (i + p), e, mul_mul_mul_comm, ← sq, pair_sq, one_mul]
  rfl

lemma pair_shift_const (h : Periodic (pair x 1) (p : ℤ)) (i : ℤ) :
    pair x p i = pair x p 0 := by
  induction i using Int.induction_on with
  | zero => rfl
  | succ k ih => exact (pair_shift h k).trans ih
  | pred k ih =>
      have h' := pair_shift h (-↑k - 1)
      rw [sub_add_cancel] at h'
      exact h'.symm.trans ih

/-- Periodic edges determine a common multiplier, either `+1` or `-1`. -/
theorem period_or_antiperiod (h : Periodic (pair x 1) (p : ℤ)) :
    Periodic x (p : ℤ) ∨ Antiperiodic (fun i => sign ℚ (x i)) (p : ℤ) := by
  by_cases hc : pair x p 0 = 1
  · left
    intro i
    exact ((pair_one_iff x _ i).mp ((pair_shift_const h i).trans hc)).symm
  · right
    have hm : pair x p 0 = -1 :=
      (sq_eq_one_iff.mp (pair_sq x p 0)).resolve_left hc
    intro i
    simp only [pair_sign x p i, pair_shift_const h, hm, neg_one_mul]

lemma periodic_edges (h : Periodic x (p : ℤ)) : Periodic (pair x 1) (p : ℤ) := by
  intro i
  simp [pair, add_right_comm i (p : ℤ), h _]

lemma antiperiodic_edges (h : Antiperiodic (fun i => sign ℚ (x i)) (p : ℤ)) :
    Periodic (pair x 1) (p : ℤ) :=
  h.mul (h.add_const 1)

lemma periodic_pair (h : Periodic (pair x 1) (p : ℤ)) (j : ℤ) :
    Periodic (pair x j) (p : ℤ) := by
  rcases period_or_antiperiod h with h' | h'
  · have hs := h'.comp (sign ℚ)
    exact hs.mul (hs.add_const j)
  · exact h'.mul (h'.add_const j)

lemma periodic_ratio (h : Periodic (pair x 1) (p : ℤ)) (j : ℤ) (n : ℕ) :
    Periodic (ratio x j n) (p : ℤ) := by
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
      intro i
      simp only [ratio, (periodic_pair h j).sub_const j i, ih.sub_const j i]

lemma periodic_g (h : Periodic (pair x 1) (p : ℤ)) (j : ℤ) :
    Periodic (g x j) (p : ℤ) := by
  intro i
  simp only [g, periodic_ratio h j _ i]

lemma periodic_localSeries (h : Periodic (pair x 1) (p : ℤ)) :
    Periodic (localSeries x) (p : ℤ) := by
  intro i
  simp only [localSeries, periodic_g h _ i]

/-- Normalization over two copies applies to every coefficient. -/
theorem S_double (h : Periodic (pair x 1) (p : ℤ)) (n : ℕ) :
    S x (2 * p) n = 2 * S x p n :=
  block_double ((periodic_localSeries h).comp (coeff n))

theorem S_antiperiodic (h : Antiperiodic (fun i => sign ℚ (x i)) (p : ℤ)) (n : ℕ) :
    S x p n = S x (2 * p) n / 2 := by
  rw [S_double (antiperiodic_edges h)]
  ring

lemma block_pair (h : Periodic (pair x 1) (p : ℤ)) (j k : ℤ) :
    block p (fun i => pair x j (i - k)) = R x p j := by
  simpa only [sub_eq_add_neg, R] using block_shift (periodic_pair h j) (-k)

lemma block_add (p : ℕ) (f g : ℤ → ℚ) :
    block p (fun i => f i + g i) = block p f + block p g := sum_add_distrib

lemma block_smul (p : ℕ) (c : ℚ) (f : ℤ → ℚ) :
    block p (fun i => c * f i) = c * block p f := (mul_sum ..).symm

@[simp] lemma block_const (p : ℕ) (c : ℚ) : block p (fun _ => c) = p * c := by
  simp [block]

theorem S_one (h : Periodic (pair x 1) (p : ℤ)) :
    S x p 1 = p + 2 * R x p 1 + R x p 2 := by
  simp only [S, local_one, block_add, block_smul, block_pair h, block_const, mul_one]

theorem S_two (h : Periodic (pair x 1) (p : ℤ)) :
    S x p 2 = p + 2 * R x p 2 + R x p 4 := by
  simp only [S, local_two, block_add, block_smul, block_pair h, block_const, mul_one]

open scoped Classical in
/-- Number of starting sites yielding the specified pattern in a whole period. -/
def count (p : ℕ) (P : ℤ → Prop) : ℚ := block p fun i => if P i then 1 else 0

open scoped Classical in
lemma count_card (p : ℕ) (P : ℤ → Prop) :
    count p P = ((range p).filter (fun i : ℕ => P i)).card := by
  unfold count block
  rw [← sum_filter]
  simp

lemma count_nonneg (p : ℕ) (P : ℤ → Prop) : 0 ≤ count p P := by
  classical
  rw [count_card]
  exact Nat.cast_nonneg _

lemma count_zero_iff {P : ℤ → Prop} (hp : 0 < p) (h : Periodic P (p : ℤ)) :
    count p P = 0 ↔ ∀ i, ¬ P i := by
  classical
  constructor
  · intro hc i hi
    have hs : Periodic (fun i => if P i then (1 : ℚ) else 0) (p : ℤ) :=
      h.comp (fun t : Prop => if t then (1 : ℚ) else 0)
    have hzero := (block_shift hs i).trans hc
    have hnonneg (k : ℕ) (_ : k ∈ range p) : 0 ≤ (if P (↑k + i) then (1 : ℚ) else 0) := by
      split <;> norm_num
    have h0 := (sum_eq_zero_iff_of_nonneg hnonneg).mp hzero 0 (mem_range.mpr hp)
    simp [hi] at h0
  · intro hn
    simp [count, block, hn]

/-- A constant triple sampled at spacing `j`, starting at `i`. -/
def Triple (x : Seq) (j i : ℤ) : Prop := x i = x (i + j) ∧ x (i + j) = x (i + j + j)

lemma triple_pair (x : Seq) (j i : ℤ) :
    Triple x j i ↔ pair x j i = 1 ∧ pair x j (i + j) = 1 := by
  simp only [Triple, pair_one_iff]

lemma periodic_triple (h : Periodic (pair x 1) (p : ℤ)) (j : ℤ) :
    Periodic (Triple x j) (p : ℤ) := by
  intro i
  apply propext
  rw [triple_pair, triple_pair x j i, periodic_pair h j i, add_right_comm i (p : ℤ),
    periodic_pair h j (i + j)]

open scoped Classical in
lemma triple_indicator (x : Seq) (j i : ℤ) :
    1 + pair x j i + pair x j (i + j) + pair x (2 * j) i =
      4 * (if Triple x j i then 1 else 0) := by
  by_cases h : Triple x j i <;> simp only [h, ↓reduceIte] <;>
    simp only [pair, Triple, two_mul, ← add_assoc] at * <;>
    cases he : x i <;> cases hf : x (i + j) <;> cases hg : x (i + j + j) <;>
    simp [he, hf, hg] at h <;> norm_num

lemma count_triple (h : Periodic (pair x 1) (p : ℤ)) (j : ℤ) :
    p + 2 * R x p j + R x p (2 * j) = 4 * count p (Triple x j) := by
  unfold count
  rw [← block_smul]
  simp_rw [← triple_indicator]
  rw [block_add, block_add, block_add, block_const, block_shift (periodic_pair h j) j]
  unfold R
  ring

theorem S_one_count (h : Periodic (pair x 1) (p : ℤ)) :
    S x p 1 = 4 * count p (Triple x 1) := by
  rw [S_one h]
  simpa using count_triple h 1

theorem S_two_count (h : Periodic (pair x 1) (p : ℤ)) :
    S x p 2 = 4 * count p (Triple x 2) := by
  rw [S_two h]
  simpa using count_triple h 2

theorem S_one_zero_iff (hp : 0 < p) (h : Periodic (pair x 1) (p : ℤ)) :
    S x p 1 = 0 ↔ ∀ i, ¬ Triple x 1 i := by
  rw [S_one_count h, mul_eq_zero, count_zero_iff hp (periodic_triple h 1)]
  norm_num

theorem S_two_zero_iff (hp : 0 < p) (h : Periodic (pair x 1) (p : ℤ)) :
    S x p 2 = 0 ↔ ∀ i, ¬ Triple x 2 i := by
  rw [S_two_count h, mul_eq_zero, count_zero_iff hp (periodic_triple h 2)]
  norm_num

/-- An alternating word of length five. -/
def Alternating (x : Seq) (i : ℤ) : Prop :=
  ¬ Mark x i ∧ ¬ Mark x (i + 1) ∧ ¬ Mark x (i + 2) ∧ ¬ Mark x (i + 3)

lemma no_adjacent_iff (x : Seq) :
    (∀ i, ¬ Triple x 1 i) ↔ ∀ i, Mark x i → ¬ Mark x (i + 1) := by
  simp only [Triple, Mark, not_and]

lemma double_step (x : Seq) (i : ℤ) (h : ¬ Mark x i) (h' : ¬ Mark x (i + 1)) :
    x i = x (i + 2) := by
  unfold Mark at h h'
  rw [add_assoc, show (1 : ℤ) + 1 = 2 by decide] at h'
  cases a : x i <;> cases b : x (i + 1) <;> cases c : x (i + 2) <;> simp_all

lemma triple_two_iff (h1 : ∀ i, ¬ Triple x 1 i) (i : ℤ) :
    Triple x 2 i ↔ Alternating x i := by
  have h := (no_adjacent_iff x).mp h1
  have aux (a : ℤ) (he : x a = x (a + 2)) : ¬ Mark x a ∧ ¬ Mark x (a + 1) := by
    have hn := h a
    unfold Mark at *
    rw [add_assoc, show (1 : ℤ) + 1 = 2 by decide] at hn ⊢
    grind
  rw [Triple, Alternating, show i + 3 = i + 2 + 1 by ring]
  constructor
  · rintro ⟨e, e'⟩
    exact ⟨(aux i e).1, (aux i e).2, aux (i + 2) e'⟩
  · rintro ⟨ha, hb, hc, hd⟩
    exact ⟨double_step x i ha hb, double_step x (i + 2) hc hd⟩

theorem S_two_alternating (hp : 0 < p) (h : Periodic (pair x 1) (p : ℤ))
    (h1 : S x p 1 = 0) : S x p 2 = 4 * count p (Alternating x) := by
  rw [S_two_count h, funext (fun i => propext (triple_two_iff ((S_one_zero_iff hp h).mp h1) i))]

theorem S_one_two_zero_iff (hp : 0 < p) (h : Periodic (pair x 1) (p : ℤ)) :
    S x p 1 = 0 ∧ S x p 2 = 0 ↔
      (∀ i, Mark x i → ¬ Mark x (i + 1)) ∧ ∀ i, ¬ Alternating x i := by
  rw [S_one_zero_iff hp h, S_two_zero_iff hp h, ← no_adjacent_iff]
  apply and_congr_right
  intro hn
  simp_rw [triple_two_iff hn]

/-- Successive marks, with a positive gap and no mark in the open interval. -/
def GapAt (x : Seq) (i d : ℤ) : Prop :=
  0 < d ∧ Mark x i ∧ Mark x (i + d) ∧ ∀ a, 0 < a → a < d → ¬ Mark x (i + a)

lemma gap_unique {i a b : ℤ} (ha : GapAt x i a) (hb : GapAt x i b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact (hb.2.2.2 a ha.1 h ha.2.2.1).elim
  · exact h
  · exact (ha.2.2.2 b hb.1 h hb.2.2.1).elim

lemma mark_in_four (ha : ∀ i, ¬ Alternating x i) (i : ℤ) :
    Mark x i ∨ Mark x (i + 1) ∨ Mark x (i + 2) ∨ Mark x (i + 3) := by
  specialize ha i
  unfold Alternating at ha
  tauto

theorem gap_alphabet (hp : 0 < p) (h : Periodic (pair x 1) (p : ℤ))
    (h12 : S x p 1 = 0 ∧ S x p 2 = 0) :
    (∃ i, Mark x i) ∧ ∀ i, Mark x i →
      ∃ d, GapAt x i d ∧ (d = 2 ∨ d = 3 ∨ d = 4) := by
  obtain ⟨hn, ha⟩ := (S_one_two_zero_iff hp h).mp h12
  constructor
  · rcases mark_in_four ha 0 with a | a | a | a <;> exact ⟨_, a⟩
  intro i hi
  have h1 := hn i hi
  have hu := mark_in_four ha (i + 1)
  rw [show i + 1 + 1 = i + 2 by ring, show i + 1 + 2 = i + 3 by ring,
    show i + 1 + 3 = i + 4 by ring] at hu
  by_cases h2 : Mark x (i + 2)
  · refine ⟨2, ⟨by decide, hi, h2, ?_⟩, Or.inl rfl⟩
    intro a ha' hb
    rwa [show a = 1 by omega]
  by_cases h3 : Mark x (i + 3)
  · refine ⟨3, ⟨by decide, hi, h3, ?_⟩, Or.inr (Or.inl rfl)⟩
    intro a ha' hb
    rcases show a = 1 ∨ a = 2 by omega with rfl | rfl <;> assumption
  refine ⟨4, ⟨by decide, hi, (hu.resolve_left h1 |>.resolve_left h2 |>.resolve_left h3), ?_⟩,
    Or.inr (Or.inr rfl)⟩
  intro a ha' hb
  rcases show a = 1 ∨ a = 2 ∨ a = 3 by omega with rfl | rfl | rfl <;> assumption

end JSR.Gap
