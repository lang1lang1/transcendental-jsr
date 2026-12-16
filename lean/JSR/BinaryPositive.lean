import JSR.BinaryLift
import JSR.ProductBound
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Binary entries and eventual positivity

Every block is a set of cyclic shifts. Cauchy–Davenport gives the growth
of the support along a fixed choice of intermediate block indices.
-/

noncomputable section
open Matrix Finset
open scoped Pointwise
namespace JSR.Binary

variable {α : Type*} [DecidableEq α] {ℓ : ℕ}

theorem row_nonneg (u : List α) (x : ZMod ℓ) (k : α × ZMod ℓ) :
    0 ≤ row u x k := by
  induction u generalizing x with
  | nil => exact le_rfl
  | cons a u ih =>
    rw [row]
    exact add_nonneg (by split <;> norm_num) (ih _)

theorem row_shift (u : List α) (x y : ZMod ℓ) (j : α) (d : ZMod ℓ) :
    row u (x+d) (j,y+d) = row u x (j,y) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    simp only [row, Prod.mk.injEq, add_left_inj, add_right_comm x d 1, ih]

theorem row_support (u : List α) (x y : ZMod ℓ) (j : α)
    (h : row u x (j,y) ≠ 0) : ∃ k : ℕ, k < u.length ∧ x + (k : ZMod ℓ) = y := by
  induction u generalizing x with
  | nil => exact (h rfl).elim
  | cons a u ih =>
    by_cases e : (a,x) = (j,y)
    · exact ⟨0, by simp, by simp [(Prod.mk.inj e).2]⟩
    obtain ⟨k, hk, he⟩ := ih (x+1) (by simpa [row, e] using h)
    exact ⟨k+1, by simpa, by rw [Nat.cast_add, Nat.cast_one, add_comm (k : ZMod ℓ),
      ← add_assoc, he]⟩

theorem row_binary (u : List α) (hu : u.length < ℓ) (x : ZMod ℓ) (k : α × ZMod ℓ) :
    row u x k = 0 ∨ row u x k = 1 := by
  induction u generalizing x with
  | nil => exact Or.inl rfl
  | cons a u ih =>
    rw [List.length_cons] at hu
    by_cases e : (a,x) = k
    · subst k
      have he : row u (x+1) (a,x) = 0 := by
        by_contra h
        obtain ⟨n,hn,en⟩ := row_support _ _ _ _ h
        have hz : ((n+1 : ℕ) : ZMod ℓ) = 0 := by
          apply add_left_cancel (a := x)
          rw [add_zero, Nat.cast_add, Nat.cast_one, add_comm (n : ZMod ℓ), ← add_assoc, en]
        have := Nat.le_of_dvd (Nat.succ_pos n) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
        omega
      simp [row, he]
    · simpa [row, e] using ih (by omega) (x+1)

variable [NeZero ℓ]

theorem row_sum (u : List α) (x : ZMod ℓ) (j : α) :
    ∑ y, row u x (j,y) = (u.count j : ℤ) := by
  induction u generalizing x with
  | nil => simp [row]
  | cons a u ih =>
    simp only [row, sum_add_distrib, ih, List.count_cons, Nat.cast_add, beq_iff_eq]
    by_cases e : a = j <;> simp [e, add_comm]

theorem row_card (u : List α) (hu : u.length < ℓ) (x : ZMod ℓ) (j : α) :
    #{y | 0 < row u x (j,y)} = u.count j := by
  have he (y : ZMod ℓ) : (if 0 < row u x (j,y) then (1 : ℤ) else 0) = row u x (j,y) := by
    rcases row_binary u hu x (j,y) with h | h <;> norm_num [h]
  have h := row_sum u x j
  conv_lhs at h => arg 2; ext y; rw [← he y]
  rw [sum_boole] at h
  exact_mod_cast h

variable [Fintype α] (V : Bool → α → List α)

theorem intProd_lift_nonneg (w : List Bool) (i j : α × ZMod ℓ) :
    0 ≤ intProd (fun s => lift ℓ (V s)) w i j := by
  induction w generalizing i j with
  | nil => simp [intProd, Matrix.one_apply]; split <;> norm_num
  | cons s w ih =>
    rw [show intProd (fun s => lift ℓ (V s)) (s :: w) =
        intProd (fun s => lift ℓ (V s)) w * lift ℓ (V s) by simp [intProd], Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (ih i k) (row_nonneg _ _ _)

/-- Residues attainable at the input block j from row (i,x) of a product. -/
def reach (w : List Bool) (i : α) (x : ZMod ℓ) (j : α) : Finset (ZMod ℓ) :=
  univ.filter fun y => 0 < intProd (fun s => lift ℓ (V s)) w (i,x) (j,y)

theorem reach_one (s : Bool) (i : α) (x : ZMod ℓ) (j : α) :
    reach V [s] i x j = univ.filter fun y => 0 < row (V s i) x (j,y) := by
  simp [reach, intProd, lift]

theorem reach_add (s : Bool) (w : List Bool) (i : α) (x : ZMod ℓ) (j : α) :
    reach V w i x j + reach V [s] j 0 j ⊆ reach V (s :: w) i x j := by
  intro z hz
  obtain ⟨y, hy, d, hd, rfl⟩ := mem_add.mp hz
  rw [reach_one] at hd
  have he : 0 < lift ℓ (V s) (j,y) (j,y+d) := by
    change 0 < row (V s j) y (j,y+d)
    have he := row_shift (V s j) (0 : ZMod ℓ) d j y
    rw [zero_add, add_comm d y] at he
    rw [he]
    exact (mem_filter.mp hd).2
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rw [show intProd (fun s => lift ℓ (V s)) (s :: w) =
      intProd (fun s => lift ℓ (V s)) w * lift ℓ (V s) by simp [intProd], Matrix.mul_apply]
  exact sum_pos' (fun k _ => mul_nonneg (intProd_lift_nonneg V w _ k) (row_nonneg _ _ _))
    ⟨(j,y), mem_univ _, mul_pos (mem_filter.mp hy).2 he⟩

theorem reach_card (hp : ℓ.Prime) (hlen : ∀ s i, (V s i).length < ℓ)
    (hnum : ∀ s i j, 2 ≤ (V s i).count j) (w : List Bool) (hw : 0 < w.length)
    (i : α) (x : ZMod ℓ) (j : α) :
    min ℓ (w.length + 1) ≤ (reach V w i x j).card := by
  have hsingle (s : Bool) (i : α) (x : ZMod ℓ) (j : α) : 2 ≤ (reach V [s] i x j).card := by
    rw [reach_one, row_card _ (hlen _ _)]
    exact hnum _ _ _
  have hℓ := hp.two_le
  induction w with
  | nil => simp at hw
  | cons s w ih =>
    by_cases hw : 0 < w.length
    · specialize ih hw
      have hj := hsingle s j 0 j
      have hn : (reach V w i x j).Nonempty := card_pos.mp (by omega)
      have hn' : (reach V [s] j (0 : ZMod ℓ) j).Nonempty := card_pos.mp (by omega)
      apply le_trans _ ((ZMod.cauchy_davenport hp hn hn').trans (card_le_card (reach_add V s w i x j)))
      rw [List.length_cons]
      omega
    · have he : w = [] := List.length_eq_zero_iff.mp (by omega)
      subst w
      exact (min_le_right ..).trans (hsingle s i x j)

theorem lift_positive (hp : ℓ.Prime) (hlen : ∀ s i, (V s i).length < ℓ)
    (hnum : ∀ s i j, 2 ≤ (V s i).count j) (w : List Bool) (hw : ℓ - 1 ≤ w.length)
    (i j : α × ZMod ℓ) : 0 < intProd (fun s => lift ℓ (V s)) w i j := by
  have hℓ := hp.two_le
  have h := reach_card V hp hlen hnum w (by omega) i.1 i.2 j.1
  rw [min_eq_left (by omega)] at h
  have he : reach V w i.1 i.2 j.1 = univ := by
    apply (card_eq_iff_eq_univ _).mp
    apply le_antisymm (card_le_univ _)
    rw [ZMod.card]
    exact h
  have hm : j.2 ∈ reach V w i.1 i.2 j.1 := by rw [he]; exact mem_univ _
  exact (mem_filter.mp hm).2

end JSR.Binary
