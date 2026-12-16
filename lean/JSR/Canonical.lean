import JSR.Return
import JSR.PathRadius

/-! # Cycles of symmetric powers in the original two-dimensional basis -/

noncomputable section
namespace JSR.Model

open JSR.Path JSR.Sym Matrix Finset
open scoped Kronecker Fin.NatCast Matrix.Norms.L2Operator

def canonicalGroup (j m : ℕ) (z : ℝ) (s : Bool) : Matrix (Slot j m) (Slot j m) ℝ :=
  tensor (finRotate j).symm (fun i => sym m (if i.val = 0 then M z s else 1))

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A : Bool → Matrix ι ι ℝ} {A' : Bool → Matrix κ κ ℝ}

theorem wordProd_kronecker (w : List Bool) :
    wordProd (fun s => A s ⊗ₖ A' s) w = wordProd A w ⊗ₖ wordProd A' w := by
  induction w with
  | nil => simp
  | cons s w ih =>
    change wordProd _ ([s] ++ w) = wordProd _ ([s] ++ w) ⊗ₖ wordProd _ ([s] ++ w)
    simp only [wordProd_append, ih, mul_kronecker_mul]
    simp [wordProd]

section Entry

variable [Zero ι] [Zero κ] {a b : List Bool → ℝ}

/-- A designated entry and a uniform entrywise bound on all word products. -/
def EntryBound (A : Bool → Matrix ι ι ℝ) (a : List Bool → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ w, wordProd A w 0 0 = a w ∧ ∀ i k, |wordProd A w i k| ≤ c * a w

theorem EntryBound.kronecker (hA : EntryBound A a) (hB : EntryBound A' b) :
    EntryBound (fun s => A s ⊗ₖ A' s) (fun w => a w * b w) := by
  obtain ⟨c, hc, h⟩ := hA
  obtain ⟨d, hd, h'⟩ := hB
  refine ⟨c * d, mul_pos hc hd, fun w => ?_⟩
  rw [wordProd_kronecker]
  constructor
  · change wordProd A w 0 0 * wordProd A' w 0 0 = _
    rw [(h w).1, (h' w).1]
  · intro i k
    rw [kroneckerMap_apply, abs_mul, mul_mul_mul_comm c]
    exact mul_le_mul ((h w).2 _ _) ((h' w).2 _ _) (abs_nonneg _)
      ((abs_nonneg _).trans ((h w).2 0 0))

theorem EntryBound.realizes {z : ℝ} (hA : EntryBound A (Path.B z)) : Path.Realizes z A := by
  obtain ⟨c, hc, h⟩ := hA
  let e : Matrix ι ι ℝ ≃ₗ[ℝ] (ι → ι → ℝ) :=
    { toFun := fun M i j => M i j
      invFun := Matrix.of
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      left_inv := by intro M; rfl
      right_inv := by intro M; rfl }
  let f := e.toContinuousLinearEquiv
  let a := ‖f.toContinuousLinearMap‖
  let b := ‖f.symm.toContinuousLinearMap‖
  have ha : 0 ≤ a := norm_nonneg f.toContinuousLinearMap
  have hb : 0 ≤ b := norm_nonneg f.symm.toContinuousLinearMap
  refine ⟨a + b * c + 1, by positivity, fun w => ?_⟩
  let N := wordProd A w
  have hp : 0 ≤ c * Path.B z w := (abs_nonneg _).trans ((h w).2 0 0)
  have hN : ‖f N‖ ≤ c * Path.B z w := by
    refine (pi_norm_le_iff_of_nonneg hp).mpr fun i => ?_
    exact (pi_norm_le_iff_of_nonneg hp).mpr fun k => (h w).2 i k
  constructor
  · calc
      Path.B z w = f N 0 0 := (h w).1.symm
      _ ≤ ‖f N 0 0‖ := Real.le_norm_self _
      _ ≤ ‖f N‖ := (norm_le_pi_norm (f N 0) 0).trans (norm_le_pi_norm (f N) 0)
      _ ≤ a * ‖N‖ := f.toContinuousLinearMap.le_opNorm N
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hb hc.le]) (norm_nonneg _)
  · calc
      ‖N‖ = ‖f.symm (f N)‖ := by rw [f.symm_apply_apply]
      _ ≤ b * ‖f N‖ := f.symm.toContinuousLinearMap.le_opNorm (f N)
      _ ≤ b * (c * Path.B z w) := mul_le_mul_of_nonneg_left hN hb
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (nonneg_of_mul_nonneg_right hp hc)

end Entry

/-- Output slot `i` after `n` letters holds indices congruent to `n - 1 - i`. -/
def residue (j : ℕ) [NeZero j] (n : ℕ) : Equiv.Perm (Fin j) :=
  Equiv.subLeft ((n : Fin j) - 1)

variable (j m : ℕ) [NeZero j]

theorem residue_step (n : ℕ) (i : Fin j) :
    residue j (n + 1) i = residue j n ((finRotate j).symm i) := by
  simp only [residue, Equiv.subLeft_apply, finRotate_symm_apply, Nat.cast_add, Nat.cast_one]
  abel

theorem residue_eq (n : ℕ) (i : Fin j) :
    n % j = (residue j (n + 1) i).val ↔ i.val = 0 := by
  rw [← Fin.val_natCast, ← Fin.ext_iff]
  simp [residue, eq_sub_iff_add_eq]

theorem canonicalGroup_wordProd (z : ℝ) (w : List Bool) :
    wordProd (canonicalGroup j m z) w =
      tensor ((finRotate j).symm ^ w.length) (fun i =>
        sym m (transfer z 1 (lane w j (residue j w.length i).val))) := by
  induction w using List.reverseRecOn with
  | nil => simp [tensor_one]
  | append_singleton w s ih =>
    rw [wordProd_append, ih, show wordProd (canonicalGroup j m z) [s] = canonicalGroup j m z s
      by simp [wordProd], canonicalGroup, tensor_mul, List.length_append, List.length_singleton,
      pow_succ]
    congr 1
    funext i
    simp only [lane_append, residue_eq]
    rw [residue_step, ← sym_mul]
    split
    · rw [transfer_append, transfer_cons, transfer_nil, one_mul, M]
    · rw [one_mul]

variable {z : ℝ}

private theorem C_mono (hz : 2 ≤ z) (w : List Bool) (x : Bool) :
    1 ≤ C z w ∧ C z w ≤ C z (x :: w) := by
  induction w generalizing x with
  | nil => simp; linarith
  | cons y w ih =>
    obtain ⟨h₁,h₂⟩ := ih y
    refine ⟨h₁.trans h₂, ?_⟩
    rw [C_cons_cons]
    cases x <;> cases y <;> simp <;> nlinarith

private theorem first_row_bound (hz : 2 ≤ z) (w : List Bool) (k : Fin 2) :
    |transfer z 1 w 0 k| ≤ C z w := by
  fin_cases k
  · have h : 1 ≤ C z w := (C_mono hz w true).1
    change |transfer z 1 w 0 0| ≤ C z w
    rw [transfer_zero_zero, show partition z 1 = C z from rfl, abs_of_pos (by linarith)]
  · cases w with
    | nil => simp
    | cons x w =>
      have h : transfer z 1 w 0 0 = C z w := transfer_zero_zero ..
      have h' := C_mono hz w x
      simp [transfer_cons, Matrix.mul_apply, Fin.sum_univ_two, T, h, abs_mul,
        show |sign ℝ x| = 1 by cases x <;> simp, abs_of_pos (by linarith : 0 < C z w), h'.2]

theorem transfer_entry_bound (hz : 2 ≤ z) (w : List Bool) (i k : Fin 2) :
    |transfer z 1 w i k| ≤ C z w := by
  fin_cases i
  · exact first_row_bound hz _ _
  · induction w using List.reverseRecOn with
    | nil => fin_cases k <;> simp
    | append_singleton w s _ =>
      have h : C z w ≤ C z (w ++ [s]) := by
        simpa using (C_mono hz w.reverse s).2.trans_eq
          (show C z (s :: w.reverse) = C z (w ++ [s]) by
            rw [← C_reverse z (w ++ [s])]; simp)
      change |transfer z 1 (w ++ [s]) 1 k| ≤ C z (w ++ [s])
      simp only [transfer_append, transfer_cons, transfer_nil, one_mul, Matrix.mul_apply,
        Fin.sum_univ_two, T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
        zero_mul, add_zero, abs_mul, abs_neg, show |sign ℝ s| = 1 by cases s <;> simp]
      exact (first_row_bound hz w k).trans h

private theorem wt_zero_iff (y : Sym.Index m) : wt y = 0 ↔ y = 0 := by
  constructor
  · intro h
    have he : Fintype.card {i // y i = 1} = 0 := congrArg Fin.val h
    have hi := Fintype.card_eq_zero_iff.mp he
    funext i
    have hne : y i ≠ 1 := fun h' => hi.false ⟨i, h'⟩
    change y i = 0
    omega
  · rintro rfl
    have hr : rep (0 : Fin (m+1)) = 0 := by funext i; simp [rep]
    exact hr ▸ wt_rep (0 : Fin (m+1))

theorem sym_transfer_zero (w : List Bool) :
    sym m (transfer z 1 w) 0 0 = C z w ^ m := by
  rw [sym_apply, sum_filter]
  simp [wt_zero_iff, rep, transfer_zero_zero, C]

theorem sym_transfer_bound (hz : 2 ≤ z) (w : List Bool) (k l : Fin (m+1)) :
    |sym m (transfer z 1 w) k l| ≤ 2 ^ m * C z w ^ m := by
  rw [sym_apply]
  apply (abs_sum_le_sum_abs ..).trans
  refine (sum_le_card_nsmul _ _ (C z w ^ m) ?_).trans ?_
  · intro y _
    rw [abs_prod]
    have h := prod_le_prod₀ (fun i (_ : i ∈ (univ : Finset (Fin m))) =>
      abs_nonneg (transfer z 1 w (rep k i) (y i)))
      (fun i _ => transfer_entry_bound hz w (rep k i) (y i))
    simpa using h
  · rw [nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith [(C_mono hz w true).1]) _)
    have h := card_filter_le (univ : Finset (Sym.Index m)) (fun y => wt y = l)
    simp only [card_univ, Sym.Index, Fintype.card_fun, Fintype.card_fin] at h
    exact_mod_cast h

theorem canonicalGroup_entryBound (hz : 0 < z) (ht : 1 / z ^ 2 ≤ 1 / 5) :
    EntryBound (canonicalGroup j m z) (fun w => bundle z w j ^ m) := by
  have hz' : 2 ≤ z := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)] at ht
    nlinarith
  refine ⟨(2 ^ m) ^ j, by positivity, fun w => ?_⟩
  have h : (∏ i : Fin j, C z (lane w j (residue j w.length i).val) ^ m) =
      bundle z w j ^ m := by
    rw [prod_pow]
    congr 1
    exact (Equiv.prod_comp (residue j w.length) (fun i => C z (lane w j i.val))).trans
      (Fin.prod_univ_eq_prod_range (fun i => C z (lane w j i)) j)
  rw [canonicalGroup_wordProd]
  constructor
  · simp only [tensor_apply, Pi.zero_apply, sym_transfer_zero, h]
  · intro a b
    rw [tensor_apply, abs_prod]
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ =>
      sym_transfer_bound m hz' _ _ _)).trans ?_
    rw [prod_mul_distrib, h]
    simp

end JSR.Model
