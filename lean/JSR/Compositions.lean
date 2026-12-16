import JSR.Expansion
import JSR.Low
import Mathlib.Combinatorics.Enumerative.Composition

/-!
# Composition expansion of the logarithmic increment

The first part arises from the logarithm. In the remaining product each
part is paired with its predecessor through a negative binomial series.
Odd parts give disjoint intervals of edge offsets measured from the final
vertex of the path.
-/

open Finset PowerSeries Function
noncomputable section
namespace JSR.Gap

/-- Prepend a positive part to a composition of the complementary degree. -/
def prependPart {n : ℕ} (s : Σ d : Fin (n + 1), Composition (n - d.val)) :
    Composition (n + 1) where
  blocks := (s.1.val + 1) :: s.2.blocks
  blocks_pos := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact Nat.succ_pos _
    · exact s.2.blocks_pos hi
  blocks_sum := by
    rw [List.sum_cons, Composition.blocks_sum]
    have := s.1.isLt
    omega

lemma prependPart_bijective (n : ℕ) : Bijective (prependPart (n := n)) := by
  constructor
  · rintro ⟨i,c⟩ ⟨j,d⟩ he
    have hh := congrArg Composition.blocks he
    simp only [prependPart, List.cons.injEq, Nat.succ.injEq] at hh
    obtain rfl : i = j := Fin.ext hh.1
    rw [Composition.ext hh.2]
  · rintro ⟨l,hl,hs⟩
    cases l with
    | nil => simp at hs
    | cons a t =>
      have ha := hl (List.mem_cons_self ..)
      rw [List.sum_cons] at hs
      let d : Fin (n+1) := ⟨a-1, by omega⟩
      let c : Composition (n-d.val) :=
        ⟨t, fun hi => hl (List.mem_cons_of_mem _ hi), by dsimp [d]; omega⟩
      refine ⟨⟨d,c⟩, Composition.ext ?_⟩
      simp [prependPart, d, c, Nat.sub_add_cancel ha]

lemma sum_by_first (n : ℕ) (f : List ℕ → ℚ) :
    (∑ c : Composition (n+1), f c.blocks) =
      ∑ d : Fin (n+1), ∑ c : Composition (n-d.val), f ((d.val + 1) :: c.blocks) := by
  rw [← (Equiv.ofBijective _ (prependPart_bijective n)).sum_comp
    (fun c => f c.blocks), Fintype.sum_sigma]
  rfl

/-- Product of the successive binomial factors, starting after the part `a`. -/
def binomialLinks : ℕ → List ℕ → ℚ
  | _, [] => 1
  | a, b :: t => (Nat.choose (a+b-1) b : ℚ) * binomialLinks b t

/-- First factor from the logarithm followed by the reciprocal-power weights. -/
def logWeight : List ℕ → ℚ
  | [] => 0
  | a :: t => (1 / (a : ℚ)) * binomialLinks a t

/-- Product of powers of successive pair correlations, read backwards. -/
def pairMonomial (x : Seq) (j : ℤ) : ℤ → List ℕ → ℚ
  | _, [] => 1
  | i, a :: t => pair x j (i-j) ^ a * pairMonomial x j (i-j) t

theorem inverse_compositions (x : Seq) (j i : ℤ) (m k n : ℕ) (hm : n ≤ m) :
    coeff n ((ratio x j m i)⁻¹ ^ (k+1)) =
      ∑ c : Composition n, binomialLinks (k+1) c.blocks * pairMonomial x j i c.blocks := by
  induction n using Nat.strong_induction_on generalizing m i k with
  | h n ih =>
    cases n with
    | zero =>
      rw [inverse_zero, sum_eq_single (Composition.ones 0)]
      · simp [Composition.ones_blocks, binomialLinks, pairMonomial]
      · intro c _ h
        exact (h (Composition.ext ((c.blocks_eq_nil.mpr rfl).trans (by simp)))).elim
      · simp
    | succ n =>
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [inverse_step, ← Fin.sum_univ_eq_sum_range, sum_by_first n
        (fun t => binomialLinks (k+1) t * pairMonomial x j i t)]
      refine sum_congr rfl fun d _ => ?_
      rw [ih _ (by omega) _ _ _ (by omega), mul_sum, mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [binomialLinks, pairMonomial, show k + 1 + (d.val + 1) - 1 = k + (d.val + 1) by omega,
        Nat.choose_symm_add (a := k)]
      ring

/-- Equation `eq:compositions` over the Mathlib type of compositions of `n`. -/
theorem compositions (x : Seq) (j i : ℤ) {n : ℕ} (hn : 0 < n) :
    -coeff n (g x j i) =
      ∑ c : Composition n, logWeight c.blocks * pairMonomial x j i c.blocks := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [log_step, ← Fin.sum_univ_eq_sum_range, sum_by_first n
    (fun t => logWeight t * pairMonomial x j i t)]
  refine sum_congr rfl fun d _ => ?_
  rw [inverse_compositions _ _ _ _ _ _ (Nat.sub_le ..), mul_sum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [logWeight, pairMonomial, Nat.cast_succ]
  ring

/-- A block of odd multiplicity contributes all its edges exactly once. -/
def oddEdges (j : ℕ) : ℤ → List ℕ → Finset ℤ
  | _, [] => ∅
  | b, a :: t =>
    (if Odd a then Ico (b - (j : ℤ)) b else ∅) ∪ oddEdges j (b - j) t

lemma oddEdges_subset (j : ℕ) (b : ℤ) (l : List ℕ) :
    oddEdges j b l ⊆ Ico (b - (j : ℤ) * l.length) b := by
  induction l generalizing b with
  | nil => simp [oddEdges]
  | cons a t ih =>
    intro k hk
    rw [oddEdges, mem_union] at hk
    rw [mem_Ico, List.length_cons, Nat.cast_succ, mul_add, mul_one]
    rcases hk with hl | hr
    · have h : k ∈ Ico (b - (j : ℤ)) b := by
        split at hl
        · exact hl
        · exact (notMem_empty _ hl).elim
      rw [mem_Ico] at h
      have hp : 0 ≤ (j : ℤ) * t.length := by positivity
      omega
    · have := mem_Ico.mp (ih _ hr)
      omega

theorem oddEdges_diameter (j : ℕ) {n : ℕ} (c : Composition n) (b : ℤ) :
    ∀ a ∈ oddEdges j b c.blocks, ∀ d ∈ oddEdges j b c.blocks,
      d - a ≤ (j : ℤ) * n - 1 := by
  intro a ha d hd
  have ha' := mem_Ico.mp (oddEdges_subset j b _ ha)
  have hd' := mem_Ico.mp (oddEdges_subset j b _ hd)
  have hh : (j : ℤ) * c.blocks.length ≤ (j : ℤ) * n := by
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast c.length_le) (by positivity)
  omega

lemma pair_oddEdges (x : Seq) (j : ℕ) (i b : ℤ) (a : ℕ) :
    pair x j (i+b-j) ^ a =
      ∏ k ∈ (if Odd a then Ico (b - (j : ℤ)) b else ∅), pair x 1 (i+k) := by
  rcases Nat.even_or_odd a with he | ho
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr he), prod_empty]
    obtain ⟨m,rfl⟩ := he
    rw [← two_mul, pow_mul, pair_sq, one_pow]
  · rw [ite_eq_left ho]
    obtain ⟨m,rfl⟩ := ho
    rw [pow_succ, pow_mul, pair_sq, one_pow, one_mul, pair_prod]
    have h := prod_Ico_add (fun k => pair x 1 (i+k)) 0 (j : ℤ) (b-j)
    simp only [zero_add, add_sub_cancel, ← add_assoc] at h
    simpa only [add_sub_assoc] using h

lemma pairMonomial_edges (x : Seq) (j : ℕ) (i b : ℤ) (l : List ℕ) :
    pairMonomial x j (i+b) l = ∏ k ∈ oddEdges j b l, pair x 1 (i+k) := by
  induction l generalizing b with
  | nil => simp [pairMonomial, oddEdges]
  | cons a t ih =>
    have hd : Disjoint (if Odd a then Ico (b - (j : ℤ)) b else ∅)
        (oddEdges j (b - j) t) := by
      split
      · refine disjoint_left.mpr fun k hk hr => ?_
        exact (not_lt_of_ge (mem_Ico.mp hk).1) (mem_Ico.mp (oddEdges_subset j _ t hr)).2
      · simp
    rw [pairMonomial, oddEdges, prod_union hd, pair_oddEdges, add_sub_assoc, ih]

/-- The original logarithm at arbitrary positive degree as a sum of edge products. -/
theorem compositions_edges (x : Seq) (j : ℕ) (i : ℤ) {n : ℕ} (hn : 0 < n) :
    -coeff n (g x j i) = ∑ c : Composition n, logWeight c.blocks *
      ∏ a ∈ oddEdges j 0 c.blocks, pair x 1 (i+a) := by
  rw [compositions _ _ _ hn]
  refine sum_congr rfl fun c _ => ?_
  rw [← pairMonomial_edges, add_zero]

/-- Periodic sum in gap coordinates, with the exact support of each composition.
The subtraction of one in the diameter reflects the half-open edge intervals. -/
theorem compositions_gap_sum {x : Seq} {p : ℕ} (h : Periodic (pair x 1) (p : ℤ))
    (j : ℕ) {n : ℕ} (hn : 0 < n) :
    block p (fun i => -coeff n (g x j i)) =
      ∑ c : Composition n, logWeight c.blocks *
        (let A := oddEdges j 0 c.blocks
         (-1 : ℚ) ^ A.card * (p - 2 * A.card * count p (Mark x)) +
           ∑ s ∈ Ioc 0 ((j : ℤ) * n - 1), ∑ w ∈ (Ioo 0 s).powerset, H A s w * N x p s w) := by
  simp_rw [compositions_edges x j _ hn]
  rw [block_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [block_smul, gap_sum h _ _ (oddEdges_diameter j c 0)]

end JSR.Gap
