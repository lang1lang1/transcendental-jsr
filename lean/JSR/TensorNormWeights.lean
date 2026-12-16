import JSR.Conjugation

/-!
# Sharp column bounds in the orbit-sum basis

Each matrix entry of a symmetric power sums as many elementary entries
as there are words in the column orbit. The number of elementary tensor
coordinates in a column is multiplicative under tensor products.
-/

noncomputable section
namespace JSR.Model

open JSR.Path JSR.Sym Matrix Finset
open scoped Kronecker

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def orbitWeight {m : ℕ} (l : Fin (m+1)) : ℝ :=
  #{x : Sym.Index m | wt x = l}

theorem orbitWeight_pos {m : ℕ} (l : Fin (m+1)) : 0 < orbitWeight l := by
  have he : (univ.filter (fun x : Sym.Index m => wt x = l)).Nonempty :=
    ⟨rep l, by simp⟩
  unfold orbitWeight
  exact_mod_cast card_pos.mpr he

theorem sum_orbitWeight (m : ℕ) : ∑ l : Fin (m+1), orbitWeight l = 2 ^ m := by
  have he := sum_fiberwise univ (@wt m) (fun _ => (1 : ℝ))
  simpa [orbitWeight, Sym.Index] using he

def slotWeight (j m : ℕ) (x : Slot j m) : ℝ := ∏ i, orbitWeight (x i)

theorem sum_slotWeight (j m : ℕ) : ∑ x, slotWeight j m x = 2 ^ (m*j) := by
  have h := Fintype.prod_sum (κ := fun _ : Fin j => Fin (m+1))
    (fun _ l => orbitWeight l)
  rw [show (∑ x, slotWeight j m x) = _ from h.symm]
  simp [sum_orbitWeight, pow_mul]

def pairWeight (u : ι → ℝ) (v : κ → ℝ) (x : ι × κ) : ℝ := u x.1 * v x.2

omit [DecidableEq ι] [DecidableEq κ] in
theorem sum_pairWeight (u : ι → ℝ) (v : κ → ℝ) :
    ∑ x, pairWeight u v x = (∑ i, u i) * ∑ j, v j := by
  simp only [pairWeight, Fintype.sum_prod_type, ← mul_sum, ← sum_mul]

def tensorWeight : Model.Index → ℝ :=
  pairWeight (pairWeight (slotWeight 1 2) (slotWeight 2 1))
    (pairWeight (pairWeight (slotWeight 1 5) (slotWeight 5 2)) (slotWeight 7 1))

set_option synthInstance.maxSize 512 in
theorem sum_tensorWeight : ∑ x, tensorWeight x = 2 ^ 26 := by
  simp only [tensorWeight, sum_pairWeight, sum_slotWeight]
  norm_num

theorem tensorWeight_pos (x : Model.Index) : 0 < tensorWeight x := by
  have h (j m : ℕ) (x : Slot j m) : 0 < slotWeight j m x :=
    prod_pos fun _ _ => orbitWeight_pos _
  exact mul_pos (mul_pos (h ..) (h ..)) (mul_pos (mul_pos (h ..) (h ..)) (h ..))

variable {z : ℝ}

/-- The column multiplicity counts the summands in the orbit formula exactly. -/
theorem sym_column (m : ℕ) (hz : 2 ≤ z) (w : List Bool) (k l : Fin (m+1)) :
    |sym m (transfer z 1 w) k l| ≤ orbitWeight l * C z w ^ m := by
  rw [sym_apply]
  apply (abs_sum_le_sum_abs ..).trans
  rw [orbitWeight, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ ?_
  intro y _
  rw [abs_prod]
  have h := prod_le_prod₀ (fun i (_ : i ∈ (univ : Finset (Fin m))) =>
    abs_nonneg (transfer z 1 w (rep k i) (y i)))
    (fun i _ => transfer_entry_bound hz w (rep k i) (y i))
  simpa using h

section

variable [Zero ι] [Zero κ] {A : Bool → Matrix ι ι ℝ} {A' : Bool → Matrix κ κ ℝ}
  {u : ι → ℝ} {v : κ → ℝ} {a b : List Bool → ℝ}

def ColumnBound (A : Bool → Matrix ι ι ℝ) (u : ι → ℝ) (a : List Bool → ℝ) : Prop :=
  ∀ w, wordProd A w 0 0 = a w ∧ ∀ i k, |wordProd A w i k| ≤ u k * a w

theorem ColumnBound.kronecker (h : ColumnBound A u a) (g : ColumnBound A' v b) :
    ColumnBound (fun s => A s ⊗ₖ A' s) (pairWeight u v) (fun w => a w * b w) := by
  intro w
  rw [wordProd_kronecker]
  constructor
  · change wordProd A w 0 0 * wordProd A' w 0 0 = _
    rw [(h w).1, (g w).1]
  · intro i k
    rw [kroneckerMap_apply, abs_mul, pairWeight, mul_mul_mul_comm (u k.1)]
    exact mul_le_mul ((h w).2 _ _) ((g w).2 _ _) (abs_nonneg _)
      ((abs_nonneg _).trans ((h w).2 0 k.1))

end

theorem canonicalGroup_column (j m : ℕ) [NeZero j] (hz : 2 ≤ z) :
    ColumnBound (canonicalGroup j m z) (slotWeight j m) (fun w => bundle z w j ^ m) := by
  intro w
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
      sym_column m hz _ _ _)).trans ?_
    rw [prod_mul_distrib, h, slotWeight]
    exact le_of_eq (congrArg (· * bundle z w j ^ m)
      (Equiv.prod_comp ((finRotate j).symm ^ w.length) (fun i => orbitWeight (b i))))

set_option synthInstance.maxSize 512 in
theorem canonical_column (hz : 2 ≤ z) :
    ColumnBound (canonical z) tensorWeight (Path.B z) := by
  have hf : 2 ≤ cubic z := hz.trans (le_add_of_nonneg_left (pow_nonneg (by linarith) _))
  have h := ((canonicalGroup_column 1 2 hz).kronecker
    (canonicalGroup_column 2 1 hz)).kronecker
    (((canonicalGroup_column 1 5 hf).kronecker
      (canonicalGroup_column 5 2 hf)).kronecker (canonicalGroup_column 7 1 hf))
  unfold Path.B canonical tensorWeight
  simpa only [pow_one, mul_assoc] using h

end JSR.Model
