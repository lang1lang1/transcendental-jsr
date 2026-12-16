import JSR.RelationsClasses

/-!
# Reduction of disjoint-orbit independence to the arithmetic input

`XieInput` states the partition and root-of-unity conclusions for this
cubic at sufficiently large positive integer parameters. The direct proof in
`JSR.Independence` establishes it in `cubic_partition`.
-/

noncomputable section
namespace JSR.Relations

open Function Finset
open scoped Classical

def weighted {ι : Type} [Fintype ι] (v : ι → ℝ) (n : ι → ℤ) : ℝ :=
  ∏ i, v i ^ n i

/-- Equal labels specify a common block. The labels need not exhaust the index type. -/
def partitionCriterion {ι : Type} [Fintype ι] (v : ι → ℝ) : Prop :=
  ∃ (label : ι → ι) (m : ι → ℕ), (∀ i, 0 < m i) ∧
    (∀ n : ι → ℤ, IsAlgebraic ℚ (weighted v n) ↔
      ∀ b, (∑ i ∈ univ with label i = b, (m i : ℤ) * n i) = 0) ∧
    ∀ n : ι → ℤ, IsAlgebraic ℚ (weighted v n) →
      ∃ k : ℕ, 0 < k ∧ weighted v n ^ k = 1

/-- Specialization of the arithmetic partition theorem used in Section 7. -/
def XieInput : Prop :=
  ∃ B : ℕ, ∀ {ι : Type} [Fintype ι] (c : ι → ℕ), (∀ i, B < c i) →
    partitionCriterion (fun i => phi (196418 * (c i : ℝ)))

variable {ι : Type} [Fintype ι] {c : ι → ℕ}

lemma weighted_pow (v : ι → ℝ) (n : ι → ℤ) (r : ℕ) :
    weighted v n ^ r = weighted (fun i => v i ^ r) n := by
  rw [weighted, weighted, ← prod_pow]
  apply prod_congr rfl
  intro i _
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

lemma partitionCriterion.pow {v : ι → ℝ} (h : partitionCriterion v) (r : ℕ) (hr : 0 < r) :
    partitionCriterion (fun i => v i ^ r) := by
  obtain ⟨label, m, hm, halves, root⟩ := h
  have ha (n : ι → ℤ) : IsAlgebraic ℚ (weighted (fun i => v i ^ r) n) ↔
      IsAlgebraic ℚ (weighted v n) := by
    rw [← weighted_pow]
    exact ⟨fun he => of_not_not fun hn => (Transcendental.pow hn hr) he, fun he => he.pow _⟩
  refine ⟨label, m, hm, fun n => (ha n).trans (halves n), ?_⟩
  intro n hn
  obtain ⟨k,hk,he⟩ := root n ((ha n).mp hn)
  refine ⟨k,hk,?_⟩
  rw [← weighted_pow, ← pow_mul, Nat.mul_comm r, pow_mul, he, one_pow]

lemma advance (a : ℕ) (ha : 0 < a) (n : ℕ) : n < T^[n] a := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    rw [iterate_succ_apply']
    exact Nat.lt_of_le_of_lt ih (lt_T (iterate_pos ha n))

theorem target_partition (hx : XieInput) (hc : ∀ i, 0 < c i) :
    partitionCriterion (fun i => targetValue (c i)) := by
  obtain ⟨B, hB⟩ := hx
  have hu := hB (fun i => T^[B] (c i)) (fun i => advance (c i) (hc i) B)
  have ht : partitionCriterion (fun i => targetValue (T^[B] (c i))) :=
    hu.pow 27 (by decide)
  simp only [target_iterate (hc _)] at ht
  obtain ⟨label, m, hm, halves, root⟩ := ht
  have r : 0 < 3 ^ B := by positivity
  have ha (n : ι → ℤ) :
      IsAlgebraic ℚ (weighted (fun i => targetValue (c i) ^ (3 ^ B : ℕ)) n) ↔
      IsAlgebraic ℚ (weighted (fun i => targetValue (c i)) n) := by
    rw [← weighted_pow]
    exact ⟨fun he => of_not_not fun hn => (Transcendental.pow hn r) he, fun he => he.pow _⟩
  refine ⟨label, m, hm, fun n => (ha n).symm.trans (halves n), ?_⟩
  intro n hn
  obtain ⟨k,hk,he⟩ := root n ((ha n).mpr hn)
  rw [← weighted_pow, ← pow_mul] at he
  exact ⟨3 ^ B * k, Nat.mul_pos r hk, he⟩

def cancellation (m : ι → ℕ) (i j k : ι) : ℤ :=
  (if k = i then (m j : ℤ) else 0) - (if k = j then (m i : ℤ) else 0)

lemma cancellation_sum (m : ι → ℕ) (label : ι → ι) {i j : ι} (he : label i = label j)
    (b : ι) :
    (∑ k ∈ univ with label k = b, (m k : ℤ) * cancellation m i j k) = 0 := by
  simp only [cancellation, mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq',
    mem_filter, mem_univ, true_and, he]
  rw [mul_comm, sub_self]

lemma cancellation_product (m : ι → ℕ) (v : ι → ℝ) (hv : ∀ i, 0 < v i) (i j : ι) :
    weighted v (cancellation m i j) = v i ^ m j / v j ^ m i := by
  unfold weighted cancellation
  simp_rw [zpow_sub₀ (hv _).ne', prod_div_distrib]
  simp [prod_ite_eq']

theorem independence (hx : XieInput) (hs : PairSeparation) : Independence := by
  intro ι inst c hc hsep n hn
  obtain ⟨label, m, hm, halves, root⟩ := target_partition hx hc
  have hinj : Injective label := by
    intro i j he
    have h := (halves _).mpr (cancellation_sum m label he)
    obtain ⟨k,hk,hk'⟩ := root _ h
    have heq := (pow_eq_one_iff_of_nonneg (product_pos hc _).le hk.ne').mp hk'
    change weighted (fun i => targetValue (c i)) (cancellation m i j) = 1 at heq
    rw [cancellation_product m _ (fun i => target_pos (hc i)), div_eq_one_iff_eq
      (pow_ne_zero _ (target_pos (hc j)).ne')] at heq
    by_contra hij
    exact hsep hij (hs _ _ _ _ (hc i) (hc j) (hm j) (hm i) heq)
  intro i
  have hb := (halves n).mp hn (label i)
  have he : (univ.filter (fun j => label j = label i)) = {i} := by
    ext j
    simp [hinj.eq_iff]
  rw [he, sum_singleton] at hb
  exact (mul_eq_zero.mp hb).resolve_left (by exact_mod_cast (hm i).ne')

end JSR.Relations
