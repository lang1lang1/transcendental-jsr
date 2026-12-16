import JSR.BinaryFactors
import Mathlib.Data.ZMod.Basic

/-!
# Substitution of row words and cyclic lifts

Each occurrence of a letter contributes the cyclic shift by its position.
When substituting words for letters, the starting position of each copy
is the sum of the lengths of the earlier copies. For triangular substitutions
we put the unchanged copy first, so each lifted diagonal block is the identity.
-/

noncomputable section
open Matrix Finset
open scoped Kronecker
namespace JSR.Binary

variable {α : Type*} [DecidableEq α] {ℓ : ℕ}

/-- The lifted row starting at residue x. -/
def row : List α → ZMod ℓ → α × ZMod ℓ → ℤ
  | [], _, _ => 0
  | j :: u, x, k => (if (j,x) = k then 1 else 0) + row u (x+1) k

def lift (ℓ : ℕ) (V : α → List α) : Matrix (α × ZMod ℓ) (α × ZMod ℓ) ℤ :=
  Matrix.of fun i k => row (V i.1) i.2 k

theorem row_append (u v : List α) (x : ZMod ℓ) (k : α × ZMod ℓ) :
    row (u ++ v) x k = row u x k + row v (x + (u.length : ZMod ℓ)) k := by
  induction u generalizing x with
  | nil => simp [row]
  | cons a u ih =>
    rw [List.cons_append, row, row, ih, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_assoc, add_comm (u.length : ZMod ℓ), add_assoc]

/-- Contributions of the starting positions in the substitution u[V]. -/
def starts (V : α → List α) : List α → ZMod ℓ → α × ZMod ℓ → ℤ
  | [], _, _ => 0
  | j :: u, x, k => (if (j,x) = k then 1 else 0) + starts V u (x + (V j).length) k

theorem starts_zero (V : α → List α) (u : List α) (x : ZMod ℓ) (k : α × ZMod ℓ)
    (h : k.1 ∉ u) : starts V u x k = 0 := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    have he : (a,x) ≠ k := by rintro rfl; simp at h
    simp only [List.mem_cons, not_or] at h
    simp [starts, he, ih _ h.2]

theorem row_flatMap [Fintype α] [NeZero ℓ] (V : α → List α) (u : List α)
    (x : ZMod ℓ) (k : α × ZMod ℓ) :
    row (u.flatMap V) x k = ∑ j, starts V u x j * lift ℓ V j k := by
  induction u generalizing x with
  | nil => simp [starts, row]
  | cons a u ih =>
    rw [List.flatMap_cons, row_append, ih]
    simp only [starts, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true]
    rfl

variable [Fintype α]

def counts (V : α → List α) : Matrix α α ℤ :=
  Matrix.of fun i j => ((V i).count j : ℤ)

theorem counts_mul (U V : α → List α) :
    counts (fun i => (U i).flatMap V) = counts U * counts V := by
  ext i j
  simp only [counts, of_apply, mul_apply]
  induction U i with
  | nil => simp
  | cons a u ih =>
    rw [List.flatMap_cons, List.count_append, Nat.cast_add, ih]
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, add_mul, sum_add_distrib,
      apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true]
    exact add_comm _ _

omit [Fintype α] in
theorem exists_counts (f : α → ℤ) (hf : ∀ i, 0 ≤ f i) (s : Finset α) :
    ∃ u : List α, ∀ j, (u.count j : ℤ) = if j ∈ s then f j else 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], fun _ => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨List.replicate (f i).toNat i ++ u, fun j => ?_⟩
    rw [List.count_append, Nat.cast_add, hu, List.count_replicate]
    by_cases h : i = j
    · subst j
      simp [hi, Int.toNat_of_nonneg (hf i)]
    · simp [h, Ne.symm h]

theorem det_rank {A : Matrix α α ℤ} (r : α → ℕ) (hd : ∀ i, A i i = 1)
    (ht : ∀ i j, A i j ≠ 0 → i = j ∨ r i < r j) : A.det = 1 := by
  have h : A.BlockTriangular r := by
    intro i j hij
    by_contra hn
    rcases ht i j hn with rfl | h
    · exact lt_irrefl _ hij
    · exact lt_asymm h hij
  rw [h.det]
  refine prod_eq_one fun a _ => ?_
  have he : A.toSquareBlock r a = 1 := by
    ext i j
    change A i.val j.val = _
    by_cases h : i = j
    · subst j
      simp [hd]
    rw [Matrix.one_apply_ne h]
    by_contra hn
    rcases ht i.val j.val hn with e | hlt
    · exact h (Subtype.ext e)
    · rw [i.property, j.property] at hlt
      exact lt_irrefl _ hlt
  rw [he, det_one]

def multiplier (ℓ : ℕ) (U V : α → List α) :
    Matrix (α × ZMod ℓ) (α × ZMod ℓ) ℤ :=
  Matrix.of fun i k => starts V (U i.1) i.2 k

theorem lift_mul [NeZero ℓ] (U V : α → List α) :
    lift ℓ (fun i => (U i).flatMap V) = multiplier ℓ U V * lift ℓ V := by
  ext i k
  exact row_flatMap V (U i.1) i.2 k

theorem tri_rows (A : Matrix α α ℤ) (r : α → ℕ) (hp : ∀ i j, 0 ≤ A i j)
    (hd : ∀ i, A i i = 1) (ht : ∀ i j, A i j ≠ 0 → i = j ∨ r i < r j) :
    ∃ U : α → List α, counts U = A ∧ ∀ (V : α → List α) (ℓ : ℕ) [NeZero ℓ],
      (multiplier ℓ U V).det = 1 := by
  choose u hu using fun i => exists_counts (A i) (hp i) (univ.erase i)
  let U := fun i => i :: u i
  have hrow (i j : α) (h : j ∈ u i) : r i < r j := by
    have hpos : (0 : ℤ) < (u i).count j := by exact_mod_cast List.count_pos_iff.mpr h
    rw [hu] at hpos
    split at hpos
    · rename_i hj
      exact (ht i j hpos.ne').resolve_left (Ne.symm (mem_erase.mp hj).1)
    · omega
  refine ⟨U, ?_, ?_⟩
  · ext i j
    simp only [counts, of_apply, U, List.count_cons, Nat.cast_add, hu]
    by_cases h : i = j
    · subst j
      simp [hd]
    · simp [h, Ne.symm h]
  · intro V ℓ hn
    apply det_rank (fun i => r i.1)
    · rintro ⟨i,x⟩
      have hi : i ∉ u i := fun h => lt_irrefl _ (hrow _ _ h)
      simp [multiplier, U, starts, starts_zero V (u i) _ (i,x) hi]
    · rintro ⟨i,x⟩ ⟨j,y⟩ h
      by_cases e : (i,x) = (j,y)
      · exact Or.inl e
      · right
        apply hrow
        by_contra hj
        change j ∉ u i at hj
        exact h (by simp only [multiplier, of_apply, U, starts, ite_eq_right e,
          starts_zero V (u i) _ (j,y) hj, add_zero])

/-- The same list works for every cyclic order. -/
theorem Factors.substitution {A : Matrix α α ℤ} (h : Factors A) (V : α → List α) :
    ∃ W : α → List α, counts W = A * counts V ∧
      ∀ (ℓ : ℕ) [NeZero ℓ], (lift ℓ W).det = A.det ^ ℓ * (lift ℓ V).det := by
  induction h generalizing V with
  | perm A p hp =>
    let U := fun i => [p i]
    have hU : counts U = A := by
      ext i j
      by_cases e : p i = j <;> simp [counts, U, hp, List.count_cons, e]
    refine ⟨fun i => (U i).flatMap V, by rw [counts_mul, hU], fun ℓ _ => ?_⟩
    have he : multiplier ℓ U V = A ⊗ₖ (1 : Matrix (ZMod ℓ) (ZMod ℓ) ℤ) := by
      ext ⟨i,x⟩ ⟨j,y⟩
      by_cases e : p i = j <;> simp [multiplier, U, starts, hp, e, Matrix.one_apply]
    rw [lift_mul, he, det_mul, det_kronecker, ZMod.card, det_one, one_pow, mul_one]
  | tri A r hp hd ht =>
    obtain ⟨U,he,hm⟩ := tri_rows A r hp hd ht
    refine ⟨fun i => (U i).flatMap V, by rw [counts_mul, he], fun ℓ _ => ?_⟩
    rw [lift_mul, det_mul, hm, det_rank r hd ht, one_pow]
  | @mul A B _ _ ih ik =>
    obtain ⟨U,hu,du⟩ := ik V
    obtain ⟨W,hw,dw⟩ := ih U
    exact ⟨W, by rw [hw, hu, Matrix.mul_assoc],
      fun ℓ _ => by rw [dw, du, det_mul, mul_pow, mul_assoc]⟩

theorem Factors.words {A : Matrix α α ℤ} (h : Factors A) :
    ∃ W : α → List α, counts W = A ∧
      ∀ (ℓ : ℕ) [NeZero ℓ], (lift ℓ W).det = A.det ^ ℓ := by
  let V : α → List α := fun i => [i]
  have hV : counts V = 1 := by
    ext i j
    by_cases e : i = j <;> simp [counts, V, e, List.count_cons, Matrix.one_apply]
  obtain ⟨W,hw,dw⟩ := h.substitution V
  refine ⟨W, by rw [hw, hV, mul_one], fun ℓ _ => ?_⟩
  have he : lift ℓ V = 1 := by
    ext i j
    simp [lift, V, row, Matrix.one_apply]
  rw [dw, he, det_one, mul_one]

end JSR.Binary
