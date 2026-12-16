import JSR.OrderedWords
import JSR.Binary

/-! # Substituting the cyclic permutation in the position matrix

The permutation acts on column vectors and sends the vector at residue y
to the one at y + 1. Residues vary fastest in the output numbering.
-/

open Matrix Polynomial Finset
noncomputable section
namespace JSR.Binary.Ordered

variable {d ℓ : ℕ}

/-- Increasing representatives of residues. -/
def residue (ℓ : ℕ) [NeZero ℓ] : Fin ℓ ≃ ZMod ℓ where
  toFun i := (i.val : ZMod ℓ)
  invFun i := ⟨i.val, ZMod.val_lt i⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv i := ZMod.natCast_zmod_val i

/-- Block number first, increasing residue second. -/
def numbering (d ℓ : ℕ) [NeZero ℓ] : (Fin d × ZMod ℓ) ≃ Fin (d * ℓ) :=
  ((Equiv.refl (Fin d)).prodCongr (residue ℓ).symm).trans finProdFinEquiv

theorem numbering_val [NeZero ℓ] (i : Fin d) (x : ZMod ℓ) :
    (numbering d ℓ (i,x)).val = x.val + ℓ * i.val := rfl

/-- Matrix of addition by one on the standard column basis. -/
def shift (ℓ : ℕ) : Matrix (ZMod ℓ) (ZMod ℓ) ℤ :=
  Matrix.of fun x y => if x = y + 1 then 1 else 0

variable [NeZero ℓ]

theorem shift_mul (M : Matrix (ZMod ℓ) (ZMod ℓ) ℤ) (x y : ZMod ℓ) :
    (shift ℓ * M) x y = M (x-1) y := by
  simp [shift, Matrix.mul_apply, ← sub_eq_iff_eq_add]

/-- Each polynomial entry is evaluated at the same permutation. -/
def blocks (ℓ : ℕ) [NeZero ℓ] (V : Fin d → List (Fin d)) :
    Matrix (Fin d × ZMod ℓ) (Fin d × ZMod ℓ) ℤ :=
  Matrix.of fun i j => (aeval (shift ℓ) (F V i.1 j.1)) i.2 j.2

def B (ℓ : ℕ) [NeZero ℓ] (V : Fin d → List (Fin d)) : Mat (d * ℓ) ℤ :=
  reindex (numbering d ℓ) (numbering d ℓ) (blocks ℓ V)

/-- The displayed matrix is the block substitution in lexicographic order. -/
theorem B_apply (V : Fin d → List (Fin d)) (i j : Fin d) (x y : ZMod ℓ) :
    B ℓ V (numbering d ℓ (i,x)) (numbering d ℓ (j,y)) =
      (∑ k ∈ positions (V i) j, shift ℓ ^ k) x y := by
  simp only [B, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, blocks, F,
    of_apply, pos_eq, map_sum, map_pow, aeval_X]

theorem pos_shift (w : List (Fin d)) (j : Fin d) (x y : ZMod ℓ) :
    (aeval (shift ℓ) (pos w j)) x y = row w (-x) (j,-y) := by
  induction w generalizing x with
  | nil => simp [pos, row]
  | cons a w ih =>
    rw [pos, map_add, map_mul, aeval_X, Matrix.add_apply, shift_mul, ih, row]
    by_cases h : a = j <;> simp [h, Matrix.one_apply, sub_eq_add_neg, add_comm]

/-- Reversal of residue coordinates converts the row convention into
the positive shift acting on columns. -/
def reverseResidue (d ℓ : ℕ) : Equiv.Perm (Fin d × ZMod ℓ) :=
  (Equiv.refl _).prodCongr (Equiv.neg _)

theorem blocks_eq (V : Fin d → List (Fin d)) :
    blocks ℓ V = reindex (reverseResidue d ℓ) (reverseResidue d ℓ) (lift ℓ V) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact pos_shift _ _ _ _

theorem B_eq (V : Fin d → List (Fin d)) :
    B ℓ V = numberedLift ((reverseResidue d ℓ).trans (numbering d ℓ)) V := by
  rw [B, blocks_eq]
  rfl

end JSR.Binary.Ordered
