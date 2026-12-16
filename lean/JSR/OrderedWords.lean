import JSR.BinaryLift
import Mathlib.Data.List.FinRange

/-! # Increasing row substitutions and position polynomials

A factor list is written in matrix product order. The rightmost factor acts
first. The ordering within a row is always the natural order on Fin d,
independent of the triangular rank used to prove the determinant formula.
-/

noncomputable section
open Matrix Finset Polynomial
namespace JSR.Binary.Ordered

variable {d : ℕ}

/-- An elementary left multiplier. A rank permits permutations of a
unitriangular matrix without changing the order of row substitution. -/
inductive Factor : Mat d ℤ → Prop where
  | perm (A : Mat d ℤ) (e : Equiv.Perm (Fin d))
      (he : ∀ i j, A i j = if e i = j then 1 else 0) : Factor A
  | tri (A : Mat d ℤ) (r : Fin d → ℕ) (hp : ∀ i j, 0 ≤ A i j)
      (hd : ∀ i, A i i = 1) (ht : ∀ i j, A i j ≠ 0 → i = j ∨ r i < r j) : Factor A

def Valid (L : List (Mat d ℤ)) : Prop := ∀ U ∈ L, Factor U

theorem factorization {A : Mat d ℤ} (h : Factors A) :
    ∃ L, Valid L ∧ L.prod = A := by
  induction h with
  | perm A e he =>
    exact ⟨[A], fun U hu => (List.mem_singleton.mp hu).symm ▸ Factor.perm A e he, by simp⟩
  | tri A r hp hd ht =>
    exact ⟨[A], fun U hu => (List.mem_singleton.mp hu).symm ▸ Factor.tri A r hp hd ht, by simp⟩
  | mul _ _ ih ik =>
    obtain ⟨L,hL,rfl⟩ := ih
    obtain ⟨M,hM,rfl⟩ := ik
    exact ⟨L ++ M, fun U hu => (List.mem_append.mp hu).elim (hL U) (hM U), List.prod_append⟩

/-- Column j contributes Uᵢⱼ copies, processed in increasing order of j. -/
def letters (U : Mat d ℤ) (i : Fin d) : List (Fin d) :=
  (List.finRange d).flatMap fun j => List.replicate (U i j).toNat j

/-- The initial word at i is [i]. Each substitution concatenates old rows. -/
def words : List (Mat d ℤ) → Fin d → List (Fin d)
  | [], i => [i]
  | U :: L, i => (letters U i).flatMap (words L)

private theorem count_copies (u : List (Fin d)) (f : Fin d → ℕ) (j : Fin d) :
    (u.flatMap fun a => List.replicate (f a) a).count j = u.count j * f j := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.flatMap_cons, List.count_append, ih, List.count_cons, List.count_replicate]
    by_cases e : a = j
    · subst a; simp [add_mul, add_comm]
    · simp [e]

theorem Factor.counts_letters {U : Mat d ℤ} (h : Factor U) :
    counts (letters U) = U := by
  have hp (i j) : 0 ≤ U i j := by
    cases h with
    | perm e he => rw [he]; split <;> norm_num
    | tri r hp hd ht => exact hp _ _
  ext i j
  simp only [counts, of_apply, letters, count_copies, List.count_finRange, one_mul,
    Int.toNat_of_nonneg (hp i j)]

theorem counts_words (L : List (Mat d ℤ)) (h : Valid L) :
    counts (words L) = L.prod := by
  induction L with
  | nil =>
    ext i j
    by_cases e : i = j <;> simp [counts, words, e, List.count_cons]
  | cons U L ih =>
    have hU := h U (by simp)
    have hL : Valid L := fun V hv => h V (List.mem_cons_of_mem _ hv)
    change counts (fun i => (letters U i).flatMap (words L)) = _
    rw [counts_mul, hU.counts_letters, ih hL, List.prod_cons]

/-- Zero-based positions occupied by j. -/
def positions (w : List (Fin d)) (j : Fin d) : Finset ℕ :=
  (range w.length).filter fun k => w[k]? = some j

/-- Recursion starting at the leftmost letter, which has degree zero. -/
def pos : List (Fin d) → Fin d → ℤ[X]
  | [], _ => 0
  | a :: w, j => (if a = j then 1 else 0) + X * pos w j

theorem pos_eq (w : List (Fin d)) (j : Fin d) :
    pos w j = ∑ k ∈ positions w j, X ^ k := by
  unfold positions
  rw [sum_filter]
  induction w with
  | nil => simp [pos]
  | cons a w ih =>
    rw [pos, ih, List.length_cons, sum_range_succ', mul_sum, add_comm]
    simp [pow_succ', mul_ite]

def F (V : Fin d → List (Fin d)) : Mat d ℤ[X] := Matrix.of fun i j => pos (V i) j

theorem eval_one (V : Fin d → List (Fin d)) :
    (F V).map (Polynomial.eval 1) = counts V := by
  ext i j
  change Polynomial.eval 1 (pos (V i) j) = ((V i).count j : ℤ)
  induction V i with
  | nil => simp [pos]
  | cons a w ih =>
    by_cases e : a = j <;> simp [pos, e, ih, add_comm]

theorem pos_append (u v : List (Fin d)) (j : Fin d) :
    pos (u ++ v) j = pos u j + X ^ u.length * pos v j := by
  induction u with
  | nil => simp [pos]
  | cons a u ih =>
    rw [List.cons_append, pos, pos, ih, List.length_cons, pow_succ']
    ring

/-- Each copy of a previous row contributes its starting monomial. -/
def offsets (V : Fin d → List (Fin d)) : List (Fin d) → Fin d → ℤ[X]
  | [], _ => 0
  | a :: u, j => (if a = j then 1 else 0) + X ^ (V a).length * offsets V u j

def step (U : Mat d ℤ) (V : Fin d → List (Fin d)) : Mat d ℤ[X] :=
  Matrix.of fun i j => offsets V (letters U i) j

theorem F_cons (U : Mat d ℤ) (L : List (Mat d ℤ)) :
    F (words (U :: L)) = step U (words L) * F (words L) := by
  ext i j : 1
  simp only [F, words, step, Matrix.mul_apply, of_apply]
  induction letters U i with
  | nil => simp [pos, offsets]
  | cons a w ih =>
    rw [List.flatMap_cons, pos_append, ih]
    simp only [offsets, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, mul_assoc, mul_sum]

private theorem offsets_zero (V : Fin d → List (Fin d)) (u : List (Fin d))
    (j : Fin d) (h : u.count j = 0) : offsets V u j = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.count_cons, Nat.add_eq_zero_iff] at h
    have hne : a ≠ j := by rintro rfl; simp at h
    simp [offsets, ih h.1, hne]

private theorem offsets_at_one (V : Fin d → List (Fin d)) (u : List (Fin d))
    (j : Fin d) : Polynomial.eval 1 (offsets V u j) = (u.count j : ℤ) := by
  induction u with
  | nil => simp [offsets]
  | cons a u ih =>
    by_cases e : a = j <;> simp [offsets, e, ih, add_comm]

/-- The multiplier for a factor has exactly its nonzero entries. -/
theorem Factor.step_zero_iff {U : Mat d ℤ} (h : Factor U)
    (V : Fin d → List (Fin d)) (i j : Fin d) : step U V i j = 0 ↔ U i j = 0 := by
  have hc : ((letters U i).count j : ℤ) = U i j := congrArg (fun M => M i j) h.counts_letters
  change offsets V (letters U i) j = 0 ↔ _
  refine ⟨fun h0 => ?_, fun hz => offsets_zero V _ j (by exact_mod_cast hc.trans hz)⟩
  rw [← hc, ← offsets_at_one V, h0, eval_zero]

private theorem offsets_monomial (V : Fin d → List (Fin d)) (u : List (Fin d))
    (j : Fin d) (h : u.count j = 1) : ∃ k : ℕ, offsets V u j = X ^ k := by
  induction u with
  | nil => simp at h
  | cons a u ih =>
    by_cases e : a = j
    · subst a
      have h0 : u.count j = 0 := by simpa using h
      exact ⟨0, by simp [offsets, offsets_zero V u j h0]⟩
    · obtain ⟨k,hk⟩ := ih (by simpa [List.count_cons, e] using h)
      exact ⟨(V a).length+k, by simp [offsets, e, hk, pow_add]⟩

private theorem tri_det (A : Mat d ℤ[X]) (r : Fin d → ℕ)
    (hd : ∀ i, ∃ k : ℕ, A i i = X ^ k)
    (ht : ∀ i j, A i j ≠ 0 → i = j ∨ r i < r j) :
    ∃ k : ℕ, A.det = X ^ k := by
  have h : A.BlockTriangular r := by
    intro i j hij
    by_contra hn
    rcases ht i j hn with rfl | h
    · exact lt_irrefl _ hij
    · exact lt_asymm h hij
  choose k hk using hd
  have hb (a : ℕ) : ∃ n : ℕ, (A.toSquareBlock r a).det = X ^ n := by
    have he : A.toSquareBlock r a = Matrix.diagonal (fun i => X ^ k i.val) := by
      ext i j : 1
      change A i.val j.val = _
      by_cases h : i = j
      · subst j
        rw [Matrix.diagonal_apply_eq, hk]
      rw [Matrix.diagonal_apply_ne _ h]
      by_contra hn
      rcases ht i.val j.val hn with e | hlt
      · exact h (Subtype.ext e)
      · rw [i.property, j.property] at hlt
        exact lt_irrefl _ hlt
    rw [he, det_diagonal]
    exact ⟨_, prod_pow_eq_pow_sum ..⟩
  choose n hn using hb
  rw [h.det]
  simp_rw [hn]
  exact ⟨_, prod_pow_eq_pow_sum ..⟩

private theorem perm_word (L : List (Fin d)) (j : Fin d) :
    (L.flatMap fun a => List.replicate (if j = a then 1 else 0) a) =
      List.replicate (L.count j) j := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, ih, List.count_cons]
    by_cases h : a = j
    · subst a
      simp [List.replicate_succ]
    · simp [h, Ne.symm h]

theorem Factor.det_step {U : Mat d ℤ} (h : Factor U) (V : Fin d → List (Fin d)) :
    ∃ k : ℕ, (step U V).det = C U.det * X ^ k := by
  have hcount (i j) : ((letters U i).count j : ℤ) = U i j :=
    congrArg (fun M => M i j) h.counts_letters
  have hs := h.step_zero_iff V
  cases h with
  | perm e he =>
    have hl (i) : letters U i = [e i] := by
      unfold letters
      simp only [he, apply_ite Int.toNat, Int.toNat_one, Int.toNat_zero, perm_word,
        List.count_finRange, List.replicate_one]
    have hm : step U V = (C : ℤ →+* ℤ[X]).mapMatrix U := by
      ext i j : 1
      by_cases h : e i = j <;> simp [step, hl, offsets, he, h]
    exact ⟨0, by rw [hm, ← RingHom.map_det, pow_zero, mul_one]⟩
  | tri r hp hd ht =>
    rw [det_rank r hd ht, map_one]
    simp only [one_mul]
    refine tri_det _ r (fun i => offsets_monomial _ _ _ ?_) ?_
    · exact_mod_cast (hcount i i).trans (hd i)
    · intro i j hn
      exact ht i j ((hs i j).not.mp hn)

theorem det_words (L : List (Mat d ℤ)) (h : Valid L) :
    ∃ k : ℕ, (F (words L)).det = C L.prod.det * X ^ k := by
  induction L with
  | nil =>
    have he : F (words ([] : List (Mat d ℤ))) = 1 := by
      ext i j : 1
      by_cases e : i = j <;> simp [F, words, pos, e, Matrix.one_apply]
    exact ⟨0, by rw [he, List.prod_nil, det_one, det_one, map_one, pow_zero, mul_one]⟩
  | cons U L ih =>
    obtain ⟨a,ha⟩ := (h U (by simp)).det_step (words L)
    obtain ⟨b,hb⟩ := ih (fun V hv => h V (List.mem_cons_of_mem _ hv))
    refine ⟨a + b, ?_⟩
    rw [F_cons, det_mul, ha, hb, List.prod_cons, det_mul, map_mul, pow_add]
    ring

theorem position_polynomial {A : Mat d ℤ} (L : List (Mat d ℤ)) (h : Valid L)
    (hA : L.prod = A) (hd : A.det = 1) :
    (F (words L)).map (Polynomial.eval 1) = A ∧ ∃ k : ℕ, (F (words L)).det = X ^ k := by
  obtain ⟨k,hk⟩ := det_words L h
  exact ⟨by rw [eval_one, counts_words L h, hA], k, by rw [hk, hA, hd, map_one, one_mul]⟩

end JSR.Binary.Ordered
