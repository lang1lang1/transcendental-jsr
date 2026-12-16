import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases

/-! Tensor products in elementary tensor coordinates, including a permutation of inputs. -/

open Finset Matrix
noncomputable section
namespace JSR

variable {I α R : Type*} [Fintype I]
  [CommRing R]

/-- Output slot i receives the vector in input slot σ i, acted on by A i. -/
def tensor (σ : Equiv.Perm I) (A : I → Matrix α α R) :
    Matrix (I → α) (I → α) R := Matrix.of fun x y => ∏ i, A i (x i) (y (σ i))

@[simp] theorem tensor_apply (σ : Equiv.Perm I) (A : I → Matrix α α R) (x y : I → α) :
    tensor σ A x y = ∏ i, A i (x i) (y (σ i)) := rfl

section
variable [DecidableEq I] [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem tensor_mul (σ τ : Equiv.Perm I) (A B : I → Matrix α α R) :
    tensor σ A * tensor τ B = tensor (τ * σ) (fun i => A i * B (σ i)) := by
  ext x y
  rw [Matrix.mul_apply, tensor_apply]
  simp only [tensor_apply, Matrix.mul_apply, Equiv.Perm.mul_apply]
  rw [Fintype.prod_sum (κ := fun _ => α)]
  refine Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl α)) _ _ fun z => ?_
  rw [← Equiv.prod_comp σ (fun i => B i (z i) (y (τ i))), ← prod_mul_distrib]
  simp [Equiv.arrowCongr_apply]

omit [DecidableEq I] [Fintype α] in
@[simp] theorem tensor_one :
    tensor (1 : Equiv.Perm I) (fun _ => (1 : Matrix α α R)) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    rw [Matrix.one_apply_eq, tensor_apply]
    exact prod_eq_one fun _ _ => Matrix.one_apply_eq _
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  rw [Matrix.one_apply_ne h, tensor_apply]
  exact prod_eq_zero (mem_univ i) (Matrix.one_apply_ne hi)

theorem tensor_isUnit (σ : Equiv.Perm I) (A : I → Matrix α α R) (h : ∀ i, IsUnit (A i)) :
    IsUnit (tensor σ A) := by
  let B : I → Matrix α α R := fun i => ↑((h (σ.symm i)).unit⁻¹)
  refine ⟨⟨tensor σ A, tensor σ.symm B, ?_, ?_⟩, rfl⟩
  · rw [tensor_mul]
    have : (fun i => A i * B (σ i)) = fun _ => 1 := by
      funext i
      simp only [B, Equiv.symm_apply_apply]
      exact (h i).unit.val_inv
    change tensor (σ⁻¹ * σ) _ = _
    rw [this, inv_mul_cancel, tensor_one]
  · rw [tensor_mul]
    have : (fun i => B i * A (σ.symm i)) = fun _ => 1 := by
      funext i
      exact (h (σ.symm i)).unit.inv_val
    change tensor (σ * σ⁻¹) _ = _
    rw [this, mul_inv_cancel, tensor_one]

end

theorem tensor_pos (σ : Equiv.Perm I) (A : I → Matrix α α ℤ)
    (h : ∀ i a b, 0 < A i a b) (x y : I → α) : 0 < tensor σ A x y :=
  prod_pos fun i _ => h i _ _

theorem tensor_map {S : Type*} [CommRing S] (f : R →+* S) (σ : Equiv.Perm I)
    (A : I → Matrix α α R) :
    (tensor σ A).map f = tensor σ (fun i => (A i).map f) := by
  ext x y
  simp [map_prod]

end JSR
