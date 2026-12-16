import JSR.OrderedLift
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Determinant of the position-polynomial lift

The columns of a transposed Vandermonde matrix give the simultaneous
eigenvectors of the cyclic shifts. The determinant is therefore the product
of the determinants at all roots of unity, one per frequency.
-/

open Matrix Polynomial Finset
open scoped Kronecker
noncomputable section
namespace JSR.Binary.Ordered

variable {d ℓ : ℕ} [NeZero ℓ] {ζ : ℂ}

/-- A character is multiplied by z on increasing the argument by one. -/
private theorem char_add_one (z : ℂ) (hz : z ^ ℓ = 1) (x : ZMod ℓ) :
    z ^ (x+1).val = z ^ x.val * z := by
  have hval : (x+1).val = (x.val + 1) % ℓ := by
    rw [← ZMod.val_natCast]
    simp
  rw [hval, ← pow_succ]
  let m := x.val + 1
  calc
    z ^ (m % ℓ) = z ^ (m % ℓ) * (z ^ ℓ) ^ (m / ℓ) := by rw [hz, one_pow, mul_one]
    _ = z ^ m := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

private theorem fourier_row (w : List (Fin d)) (j : Fin d) (z : ℂ) (hz : z ^ ℓ = 1)
    (x : ZMod ℓ) :
    ∑ y : ZMod ℓ, (row w x (j,y) : ℂ) * z ^ y.val =
      z ^ x.val * aeval z (pos w j) := by
  induction w generalizing x with
  | nil => simp [row, pos]
  | cons a w ih =>
    simp only [row, Int.cast_add, add_mul, sum_add_distrib, ih, char_add_one z hz,
      pos, map_add, map_mul, aeval_X]
    by_cases h : a = j
    · simp [h, mul_add, mul_assoc]
    · simp [h, mul_assoc]

def fourier (ℓ : ℕ) [NeZero ℓ] (ζ : ℂ) : Matrix (ZMod ℓ) (ZMod ℓ) ℂ :=
  reindex (residue ℓ) (residue ℓ) (vandermonde (fun j : Fin ℓ => ζ ^ j.val))ᵀ

theorem fourier_apply (x k : ZMod ℓ) : fourier ℓ ζ x k = (ζ ^ k.val) ^ x.val := rfl

theorem fourier_det (hζ : IsPrimitiveRoot ζ ℓ) : (fourier ℓ ζ).det ≠ 0 := by
  rw [fourier, det_reindex_self, det_transpose, det_vandermonde_ne_zero_iff]
  exact fun i j h => Fin.ext (hζ.pow_inj i.isLt j.isLt h)

/-- Matrix over the complex numbers at a given frequency. -/
def atRoot (V : Fin d → List (Fin d)) (z : ℂ) : Mat d ℂ :=
  (aeval z : ℤ[X] →ₐ[ℤ] ℂ).toRingHom.mapMatrix (F V)

theorem diagonalize (V : Fin d → List (Fin d)) (hζ : IsPrimitiveRoot ζ ℓ) :
    (Int.castRingHom ℂ).mapMatrix (lift ℓ V) * ((1 : Mat d ℂ) ⊗ₖ fourier ℓ ζ) =
      ((1 : Mat d ℂ) ⊗ₖ fourier ℓ ζ) *
        blockDiagonal (fun k : ZMod ℓ => atRoot V (ζ ^ k.val)) := by
  ext ⟨i,x⟩ ⟨j,k⟩
  have hz : (ζ ^ k.val) ^ ℓ = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    blockDiagonal_apply, ite_mul, mul_ite, one_mul, zero_mul, mul_zero, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true, fourier_apply]
  exact fourier_row (V i) j _ hz x

theorem det_roots (V : Fin d → List (Fin d)) (hζ : IsPrimitiveRoot ζ ℓ) :
    ((B ℓ V).det : ℂ) = ∏ k : ZMod ℓ, aeval (ζ ^ k.val) (F V).det := by
  have hn : ((1 : Mat d ℂ) ⊗ₖ fourier ℓ ζ).det ≠ 0 := by
    rw [det_kronecker, det_one, one_pow, one_mul]
    exact pow_ne_zero _ (fourier_det hζ)
  have h := congrArg Matrix.det (diagonalize V hζ)
  rw [det_mul, det_mul, mul_comm _ (blockDiagonal _).det, det_blockDiagonal,
    ← RingHom.map_det] at h
  rw [B_eq, numberedLift, det_reindex_self]
  refine (mul_right_cancel₀ hn h).trans ?_
  refine prod_congr rfl fun k _ => ?_
  rw [atRoot, ← RingHom.map_det]
  rfl

theorem roots_prod (hζ : IsPrimitiveRoot ζ ℓ) (ho : Odd ℓ) :
    ∏ k : ZMod ℓ, ζ ^ k.val = 1 := by
  rw [prod_pow_eq_pow_sum, ← Equiv.sum_comp (residue ℓ)]
  have hval (k : Fin ℓ) : (residue ℓ k).val = k.val := ZMod.val_natCast_of_lt k.isLt
  simp_rw [hval]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => k) ℓ, sum_range_id]
  obtain ⟨m,hm⟩ := ho
  rw [show ℓ * (ℓ - 1) / 2 = ℓ * m by
    rw [show ℓ - 1 = m * 2 by omega, ← mul_assoc, Nat.mul_div_cancel _ (by decide)]]
  rw [pow_mul, hζ.pow_eq_one, one_pow]

theorem det_B (V : Fin d → List (Fin d)) (ho : Odd ℓ)
    (hm : ∃ n : ℕ, (F V).det = X ^ n) : (B ℓ V).det = 1 := by
  obtain ⟨n,hn⟩ := hm
  have hζ := Complex.isPrimitiveRoot_exp ℓ (NeZero.ne _)
  have h := det_roots V hζ
  simp only [hn, map_pow, aeval_X] at h
  rw [prod_pow, roots_prod hζ ho, one_pow] at h
  exact_mod_cast h

end JSR.Binary.Ordered
