import JSR.Paths
import JSR.Symmetric
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The integral change of basis and the return map in each cycle of tensor factors. -/

noncomputable section
namespace JSR.Model

open Matrix JSR.Sym

variable {R S : Type*} [CommRing R] [CommRing S]

abbrev Two (R : Type*) := Matrix (Fin 2) (Fin 2) R

def W (R : Type*) [CommRing R] : Two R := !![2,1;1,1]

def middle (c : R) (s : Bool) : Two R :=
  !![c, c + sign R s; c - sign R s, c]

def wrap (j : ℕ) (c : R) (s : Bool) : Two R :=
  W R ^ (7 - j) * (middle c s * W R ^ 6)

def changeBasis (R : Type*) [CommRing R] : Two R := !![377,-233;233,377]

theorem W_six : W R ^ 6 = !![233,144;144,89] := by
  norm_num [W, pow_succ, Matrix.mul_fin_two]

theorem det_W : (W R).det = 1 := by norm_num [W, det_fin_two]

theorem det_changeBasis : (changeBasis R).det = 196418 := by
  norm_num [changeBasis, det_fin_two]

theorem det_middle (c : R) (s : Bool) : (middle c s).det = 1 := by
  cases s <;> simp [middle, det_fin_two] <;> ring

theorem det_wrap (j : ℕ) (c : R) (s : Bool) : (wrap j c s).det = 1 := by
  simp [wrap, det_mul, det_pow, det_W, det_middle]

theorem conjugate (c : R) (s : Bool) :
    W R ^ 6 * (middle c s * W R ^ 6) * changeBasis R =
      changeBasis R * Path.M (196418 * c) s := by
  simp only [W_six, middle, changeBasis, Path.M_eq, Matrix.mul_fin_two]
  ring_nf

theorem wrap_intertwine {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 7) (c : R) (s : Bool) :
    W R ^ (j-1) * wrap j c s * changeBasis R =
      changeBasis R * Path.M (196418 * c) s := by
  rw [wrap, ← mul_assoc, ← pow_add, show j - 1 + (7 - j) = 6 by omega, conjugate]

theorem W_pos (i k : Fin 2) : 0 < W ℤ i k := by
  fin_cases i <;> fin_cases k <;> norm_num [W]

theorem wrap_pos (j : ℕ) {c : ℤ} (hc : 0 < c) (s : Bool) (i k : Fin 2) :
    2 ≤ wrap j c s i k := by
  unfold wrap
  generalize (7 - j) = n
  induction n generalizing i with
  | zero =>
    rw [pow_zero, one_mul, W_six]
    cases s <;> fin_cases i <;> fin_cases k <;>
      norm_num [middle, Matrix.mul_fin_two] <;> omega
  | succ n ih =>
    rw [pow_succ', mul_assoc, Matrix.mul_apply, Fin.sum_univ_two]
    have h₁ := ih 0
    have h₂ := ih 1
    fin_cases i <;> norm_num [W] at * <;> omega

theorem map_W (f : R →+* S) : (W R).map f = W S := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [W, ← one_add_one_eq_two]

theorem map_wrap (f : R →+* S) (j : ℕ) (c : R) (s : Bool) :
    (wrap j c s).map f = wrap j (f c) s := by
  have hw : f.mapMatrix (W R) = W S := map_W f
  have hm : f.mapMatrix (middle c s) = middle (f c) s := by
    change (middle c s).map f = _
    ext i k
    cases s <;> fin_cases i <;> fin_cases k <;> simp [middle]
  change f.mapMatrix (wrap j c s) = _
  simp only [wrap, map_mul, map_pow, hw, hm]

abbrev Slot (j m : ℕ) := Fin j → Fin (m+1)

def group (j m : ℕ) (c : R) (s : Bool) : Matrix (Slot j m) (Slot j m) R :=
  tensor (finRotate j).symm (fun i => sym m (if i.val = 0 then wrap j c s else W R))

theorem group_isUnit (j m : ℕ) (c : R) (s : Bool) : IsUnit (group j m c s) := by
  apply tensor_isUnit
  intro i
  apply sym_isUnit
  rw [Matrix.isUnit_iff_isUnit_det]
  split <;> simp [det_wrap, det_W]

theorem group_pos (j m : ℕ) {c : ℤ} (hc : 0 < c) (s : Bool) (x y : Slot j m) :
    0 < group j m c s x y := by
  apply tensor_pos
  intro i
  apply sym_pos
  intro a b
  split
  · exact lt_of_lt_of_le (by decide : (0 : ℤ) < 2) (wrap_pos _ hc _ _ _)
  · exact W_pos _ _

theorem map_group (f : R →+* S) (j m : ℕ) (c : R) (s : Bool) :
    (group j m c s).map f = group j m (f c) s := by
  rw [group, tensor_map, group]
  congr 1
  funext i
  rw [sym_map]
  split <;> simp [map_wrap, map_W]

end JSR.Model
