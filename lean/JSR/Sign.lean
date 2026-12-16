import Mathlib.Algebra.Ring.Basic

namespace JSR

/-- Boolean letters interpreted as signs. -/
def sign (R : Type*) [Ring R] (s : Bool) : R := if s then 1 else -1

variable {R : Type*} [Ring R]

@[simp] theorem sign_true : sign R true = 1 := rfl
@[simp] theorem sign_false : sign R false = -1 := rfl

@[simp] theorem sign_not (s : Bool) : sign R (!s) = -sign R s := by
  cases s <;> simp

@[simp] theorem sign_mul_self (s : Bool) : sign R s * sign R s = 1 := by
  cases s <;> simp

@[simp] theorem sign_sq (s : Bool) : sign R s ^ 2 = 1 := by
  rw [pow_two, sign_mul_self]

end JSR
