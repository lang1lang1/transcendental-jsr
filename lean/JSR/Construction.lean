import JSR.Return
import Mathlib.Logic.Equiv.Fin.Basic
import JSR.Problem
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.Polynomial.Degree.Units

/-! Five cycles of symmetric powers and their integral polynomial realization. -/

open Matrix Polynomial
open scoped Kronecker
noncomputable section
namespace JSR.Model

variable {R S α β : Type*} [CommRing R] [CommRing S]

abbrev LeftIndex := Slot 1 2 × Slot 2 1
abbrev RightIndex := (Slot 1 5 × Slot 5 2) × Slot 7 1
abbrev Index := LeftIndex × RightIndex

theorem slot_card (j m : ℕ) : Fintype.card (Slot j m) = (m+1)^j := by
  simp [Slot]

theorem left_card : Fintype.card LeftIndex = 12 := by
  rw [Fintype.card_prod, slot_card, slot_card]
  rfl

theorem right_card : Fintype.card RightIndex = 186624 := by
  simp only [RightIndex, Fintype.card_prod, slot_card]
  norm_num

theorem index_card : Fintype.card Index = dim := by
  rw [Fintype.card_prod, left_card, right_card]
  rfl

/-- The second coordinate is the faster index. -/
def grid {a b : ℕ} (f : α ≃ Fin a) (g : β ≃ Fin b) : α × β ≃ Fin (a*b) :=
  (f.prodCongr g).trans finProdFinEquiv

/-- Read the first tensor position as the most significant digit. -/
def slotNumber (m : ℕ) : (j : ℕ) → Slot j m ≃ Fin ((m+1)^j)
  | 0 => by rw [pow_zero]; exact Equiv.ofUnique _ _
  | j+1 =>
    (Fin.consEquiv (fun _ : Fin (j+1) => Fin (m+1))).symm.trans
      ((grid (Equiv.refl _) (slotNumber m j)).trans (finCongr (pow_succ' (m+1) j).symm))

theorem slotNumber_succ (m j : ℕ) (u : Slot (j+1) m) :
    (slotNumber m (j+1) u).val =
      (slotNumber m j (fun i => u i.succ)).val + (m+1)^j * (u 0).val := by
  rw [slotNumber]
  rfl

/-- Lexicographic numbering in the order of the five path families. -/
def numbering : Index ≃ Fin dim :=
  grid (grid (slotNumber 2 1) (slotNumber 1 2))
    (grid (grid (slotNumber 5 1) (slotNumber 2 5)) (slotNumber 1 7))

def gamma (c : R) := c * ((196418 * c) ^ 2 + 1)

def integral (c : R) (s : Bool) : Matrix Index Index R :=
  (group 1 2 c s ⊗ₖ group 2 1 c s) ⊗ₖ
    ((group 1 5 (gamma c) s ⊗ₖ group 5 2 (gamma c) s) ⊗ₖ group 7 1 (gamma c) s)

def P (s : Bool) : Mat dim ℤ[X] := reindex numbering numbering (integral X s)

theorem map_kronecker (f : R →+* S) (A : Matrix α α R) (B : Matrix β β R) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp

theorem map_integral (f : R →+* S) (c : R) (s : Bool) :
    (integral c s).map f = integral (f c) s := by
  have h : f (gamma c) = gamma (f c) := by
    unfold gamma
    rw [map_mul, map_add, map_pow, map_mul, map_ofNat, map_one]
  simp only [integral, map_kronecker, map_group, h]

theorem reindex_map {n : ℕ} (e : α ≃ Fin n) (A : Matrix α α R) (f : R →+* S) :
    (reindex e e A).map f = reindex e e (A.map f) := rfl

theorem eval_P (c : ℕ) (s : Bool) :
    evalPair P c s = reindex numbering numbering (integral (c : ℤ) s) := by
  have e := map_integral (Polynomial.evalRingHom (c : ℤ)) X s
  rw [show (evalRingHom (c : ℤ)) X = (c : ℤ) by exact eval_X] at e
  change (reindex numbering numbering (integral X s)).map (evalRingHom (c : ℤ)) = _
  rw [reindex_map, e]

theorem real_P (c : ℕ) (s : Bool) :
    asReal (evalPair P c) s = reindex numbering numbering (integral (c : ℝ) s) := by
  rw [asReal, eval_P]
  have e := map_integral (Int.castRingHom ℝ) (c : ℤ) s
  rw [map_natCast] at e
  change (reindex numbering numbering (integral (c : ℤ) s)).map (Int.castRingHom ℝ) = _
  rw [reindex_map, e]

theorem pos_integral {c : ℤ} (hc : 0 < c) (s : Bool) (x y : Index) :
    0 < integral c s x y := by
  have hg : 0 < gamma c := by unfold gamma; positivity
  exact mul_pos (mul_pos (group_pos 1 2 hc s _ _) (group_pos 2 1 hc s _ _))
    (mul_pos (mul_pos (group_pos 1 5 hg s _ _) (group_pos 5 2 hg s _ _))
      (group_pos 7 1 hg s _ _))

theorem pos_P {c : ℕ} (hc : 0 < c) (s : Bool) : StrictlyPositive (evalPair P c s) := by
  rw [eval_P]
  exact fun i j => pos_integral (by exact_mod_cast hc) s (numbering.symm i) (numbering.symm j)

section
variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem kron_unit {A : Matrix α α R} {B : Matrix β β R} (ha : IsUnit A) (hb : IsUnit B) :
    IsUnit (A ⊗ₖ B) := by
  rw [isUnit_iff_isUnit_det, det_kronecker]
  exact ((A.isUnit_iff_isUnit_det.mp ha).pow _).mul ((B.isUnit_iff_isUnit_det.mp hb).pow _)

theorem even_det {A : Matrix α α ℤ[X]} (ha : IsUnit A) (n : ℕ) :
    A.det ^ (2 * n) = 1 := by
  obtain ⟨u, hu, he⟩ := Polynomial.isUnit_iff.mp (A.isUnit_iff_isUnit_det.mp ha)
  rw [← he, pow_mul]
  rcases Int.isUnit_iff.mp hu with rfl | rfl <;> simp

theorem kron_det {A : Matrix α α ℤ[X]} {B : Matrix β β ℤ[X]}
    (ha : IsUnit A) (hb : IsUnit B) (ea : Even (Fintype.card α)) (eb : Even (Fintype.card β)) :
    (A ⊗ₖ B).det = 1 := by
  obtain ⟨a,ea⟩ := even_iff_exists_two_mul.mp ea
  obtain ⟨b,eb⟩ := even_iff_exists_two_mul.mp eb
  rw [det_kronecker, ea, eb, even_det ha, even_det hb, one_mul]

end

set_option synthInstance.maxSize 512 in
theorem det_P (s : Bool) : (P s).det = 1 := by
  rw [P, det_reindex_self]
  exact kron_det
    (kron_unit (group_isUnit 1 2 X s) (group_isUnit 2 1 X s))
    (kron_unit (kron_unit (group_isUnit 1 5 (gamma X) s) (group_isUnit 5 2 (gamma X) s))
      (group_isUnit 7 1 (gamma X) s))
    (by rw [left_card]; decide) (by rw [right_card]; decide)

theorem small_parameter {c : ℕ} (hc : 0 < c) :
    1 / (196418 * (c : ℝ)) ^ 2 ≤ 1 / (2 : ℝ)^35 := by
  have h : (1 : ℝ) ≤ c := by exact_mod_cast hc
  apply one_div_le_one_div_of_le (by norm_num)
  calc
    (2 : ℝ) ^ 35 ≤ 196418 ^ 2 := by norm_num
    _ ≤ (196418 * (c : ℝ)) ^ 2 := by gcongr; exact le_mul_of_one_le_right (by norm_num) h

end JSR.Model
