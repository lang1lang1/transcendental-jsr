import JSR.Matching
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Transfer matrices and exact elimination

The two-letter block `[s, !s]` and the next free letter act through an
intertwining matrix. No inverse of this matrix is needed, so the elimination
identity holds over any commutative ring, including the polynomial ring.
-/

namespace JSR.Path

variable {R : Type*} [CommRing R]

def T (z t : R) (s : Bool) : Matrix (Fin 2) (Fin 2) R :=
  !![z, t * sign R s; -sign R s, 0]

def M (z : R) := T z 1

theorem M_eq (z : R) (s : Bool) : M z s = !![z, sign R s; -sign R s, 0] := by
  simp [M, T]

@[simp] theorem det_T (z t : R) (s : Bool) : (T z t s).det = t := by
  simp [T, Matrix.det_fin_two, mul_assoc]

@[simp] theorem det_M (z : R) (s : Bool) : (M z s).det = 1 := det_T _ _ _

/-- The first letter acts first, so the last matrix occurs on the left. -/
def transfer (z t : R) (w : List Bool) := (w.map (T z t)).reverse.prod

@[simp] theorem transfer_nil (z t : R) : transfer z t [] = 1 := rfl

theorem transfer_cons (z t : R) (x : Bool) (w : List Bool) :
    transfer z t (x :: w) = transfer z t w * T z t x := by
  simp [transfer]

theorem transfer_append (z t : R) (v w : List Bool) :
    transfer z t (v ++ w) = transfer z t w * transfer z t v := by
  simp [transfer]

theorem det_transfer (z t : R) (w : List Bool) :
    (transfer z t w).det = t ^ w.length := by
  induction w with
  | nil => simp
  | cons x w ih => simp [transfer_cons, Matrix.det_mul, ih, pow_succ]

theorem transfer_zero_zero (z t : R) (w : List Bool) :
    transfer z t w 0 0 = partition z t w := by
  induction w using List.twoStepInduction with
  | nil | singleton => simp [transfer_cons, T]
  | cons_cons x y w ih ih' =>
    have aux : transfer z t (y :: w) 0 1 = partition z t w * (t * sign R y) := by
      simp [transfer_cons, Matrix.mul_apply, Fin.sum_univ_two, ih, T]
    rw [transfer_cons, Matrix.mul_apply, Fin.sum_univ_two, aux, ih' y, partition_cons_cons]
    simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
    ring

theorem M_prod_zero_zero (z : R) (w : List Bool) :
    (w.map (M z)).reverse.prod 0 0 = C z w :=
  transfer_zero_zero z 1 w

private theorem transfer_reverse_cons (z t : R) (x : Bool) (w : List Bool) :
    transfer z t (x :: w).reverse = T z t x * transfer z t w.reverse := by
  simp [transfer_append, transfer_cons]

theorem partition_reverse (z t : R) (w : List Bool) :
    partition z t w.reverse = partition z t w := by
  induction w using List.twoStepInduction with
  | nil | singleton => simp
  | cons_cons x y w ih ih' =>
    have aux : transfer z t (y :: w).reverse 1 0 = -sign R y * partition z t w := by
      rw [transfer_reverse_cons, Matrix.mul_apply, Fin.sum_univ_two, transfer_zero_zero, ih]
      simp [T]
    rw [← transfer_zero_zero, transfer_reverse_cons, Matrix.mul_apply, Fin.sum_univ_two,
      aux, transfer_zero_zero, ih' y, partition_cons_cons]
    simp only [T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
    ring

@[simp] theorem F_reverse (t : R) (w : List Bool) : F t w.reverse = F t w :=
  partition_reverse _ _ _

@[simp] theorem C_reverse (z : R) (w : List Bool) : C z w.reverse = C z w :=
  partition_reverse _ _ _

/-- Separate the matchings according to whether the last edge is chosen. -/
theorem F_append_pair (t : R) (w : List Bool) (x y : Bool) :
    F t (w ++ [x, y]) = F t (w ++ [x]) - t * sign R x * sign R y * F t w := by
  rw [← F_reverse t (w ++ [x, y]), ← F_reverse t (w ++ [x])]
  simp [F_cons_cons]
  ring

theorem C_append_pair (z : R) (w : List Bool) (x y : Bool) :
    C z (w ++ [x, y]) = z * C z (w ++ [x]) - sign R x * sign R y * C z w := by
  rw [← C_reverse z (w ++ [x, y]), ← C_reverse z (w ++ [x])]
  simp [C_cons_cons]
  ring

/-- Pad both ends of the word and every space between letters with the same pair. -/
def expand (s : Bool) : List Bool → List Bool
  | [] => [s, !s]
  | x :: w => s :: (!s) :: x :: expand s w

@[simp] theorem length_expand (s : Bool) (w : List Bool) :
    (expand s w).length = 3 * w.length + 2 := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [expand, ih, mul_add]

def intertwiner (z : R) (s : Bool) : Matrix (Fin 2) (Fin 2) R :=
  !![1, -z * sign R s; 0, z ^ 2 + 1]

theorem block_intertwine (z : R) (s x : Bool) :
    M z x * (M z (!s) * M z s) * intertwiner z s =
      intertwiner z s * M (z ^ 3 + z) x := by
  cases s <;> simp only [M_eq, intertwiner, sign_true, sign_false, Bool.not_true,
    Bool.not_false, Matrix.mul_fin_two] <;> ring_nf

theorem transfer_expand (z : R) (s : Bool) (w : List Bool) :
    transfer z 1 (expand s w) * intertwiner z s =
      (M z (!s) * M z s * intertwiner z s) * transfer (z ^ 3 + z) 1 w := by
  induction w with
  | nil => simp [expand, transfer_cons, M]
  | cons x w ih =>
    rw [expand, transfer_cons, transfer_cons, transfer_cons, transfer_cons]
    have h := block_intertwine z s x
    unfold M at h ih ⊢
    rw [mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (T z 1 (!s)),
      ← mul_assoc (T z 1 x), h, ← mul_assoc, ih, mul_assoc]

/-- Exact finite path elimination, including the empty word. -/
theorem C_expand (z : R) (s : Bool) (w : List Bool) :
    C z (expand s w) = (z ^ 2 + 1) * C (z ^ 3 + z) w := by
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) R => A 0 0) (transfer_expand z s w)
  have hB : M z (!s) * M z s * intertwiner z s =
      !![z ^ 2 + 1, 0; z * sign R s, 1] := by
    cases s <;> simp only [M_eq, intertwiner, sign_true, sign_false, Bool.not_true,
      Bool.not_false, Matrix.mul_fin_two] <;> ring_nf
  rw [hB] at h
  simpa [Matrix.mul_apply, Fin.sum_univ_two, intertwiner, transfer_zero_zero, C] using h

end JSR.Path
