import JSR.TensorNormWeights

/-!
# The ambient tensor product and its symmetric subspace

The columns of `orbitBasis` are products of orbit sums in elementary
Euclidean coordinates. Their Gram matrix is diagonal, and the full tensor
action on these columns intertwines with the canonical matrices.
-/

noncomputable section
namespace JSR.Model

open JSR.Path JSR.Sym Matrix Finset
open scoped Kronecker

variable {I α β γ ι κ : Type*} [Fintype I] [DecidableEq I]

/-- Rectangular version of the tensor operation for basis inclusions. -/
private def rect (σ : Equiv.Perm I) (A : I → Matrix α β ℝ) :
    Matrix (I → α) (I → β) ℝ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y (σ i))

private theorem rect_mul [Fintype β] (σ τ : Equiv.Perm I)
    (A : I → Matrix α β ℝ) (B : I → Matrix β γ ℝ) :
    rect σ A * rect τ B = rect (τ * σ) (fun i => A i * B (σ i)) := by
  ext x y
  simp only [Matrix.mul_apply, rect, of_apply, Equiv.Perm.mul_apply]
  rw [Fintype.prod_sum (κ := fun _ => β)]
  refine Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl β)) _ _ fun z => ?_
  rw [← Equiv.prod_comp σ (fun i => B i (z i) (y (τ i))), ← prod_mul_distrib]
  simp [Equiv.arrowCongr_apply]

theorem sym_gram (m : ℕ) : (basis m ℝ)ᵀ * basis m ℝ = diagonal orbitWeight := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases h : i = j
  · subst j
    simp [basis, orbitWeight, ← sum_filter, filter_filter]
  · rw [diagonal_apply_ne _ h]
    apply sum_eq_zero
    intro y _
    by_cases he : wt y = i
    · simp [basis, he, h]
    · simp [basis, he]

abbrev AmbientSlot (j m : ℕ) := Fin j → Sym.Index m

def slotBasis (j m : ℕ) : Matrix (AmbientSlot j m) (Slot j m) ℝ :=
  rect 1 fun _ => basis m ℝ

theorem slot_gram (j m : ℕ) :
    (slotBasis j m)ᵀ * slotBasis j m = diagonal (slotWeight j m) := by
  have he : (slotBasis j m)ᵀ = rect (1 : Equiv.Perm (Fin j)) (fun _ => (basis m ℝ)ᵀ) := rfl
  rw [he, slotBasis, rect_mul, one_mul]
  simp only [sym_gram]
  ext x y
  by_cases h : x = y
  · subst y
    simp [rect, slotWeight]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [diagonal_apply_ne _ h]
    exact prod_eq_zero (mem_univ i) (diagonal_apply_ne _ hi)

def ambientGroup (j m : ℕ) (z : ℝ) (s : Bool) :
    Matrix (AmbientSlot j m) (AmbientSlot j m) ℝ :=
  tensor (finRotate j).symm (fun i => power m (if i.val = 0 then M z s else 1))

theorem slot_intertwines (j m : ℕ) (z : ℝ) (s : Bool) :
    ambientGroup j m z s * slotBasis j m = slotBasis j m * canonicalGroup j m z s := by
  let A : Fin j → Two ℝ := fun i => if i.val = 0 then M z s else 1
  change rect (finRotate j).symm (fun i => power m (A i)) * slotBasis j m =
    slotBasis j m * rect (finRotate j).symm (fun i => sym m (A i))
  rw [slotBasis, rect_mul, rect_mul, one_mul, mul_one]
  simp only [Equiv.Perm.one_apply, intertwine]

abbrev AmbientIndex := (AmbientSlot 1 2 × AmbientSlot 2 1) ×
  ((AmbientSlot 1 5 × AmbientSlot 5 2) × AmbientSlot 7 1)

def orbitBasis : Matrix AmbientIndex Model.Index ℝ :=
  (slotBasis 1 2 ⊗ₖ slotBasis 2 1) ⊗ₖ
    ((slotBasis 1 5 ⊗ₖ slotBasis 5 2) ⊗ₖ slotBasis 7 1)

def ambient (z : ℝ) (s : Bool) : Matrix AmbientIndex AmbientIndex ℝ :=
  (ambientGroup 1 2 z s ⊗ₖ ambientGroup 2 1 z s) ⊗ₖ
    ((ambientGroup 1 5 (cubic z) s ⊗ₖ ambientGroup 5 2 (cubic z) s) ⊗ₖ
      ambientGroup 7 1 (cubic z) s)

section

variable [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq κ]

theorem kron_gram {U : Matrix α ι ℝ} {V : Matrix β κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (h : Uᵀ * U = diagonal u) (g : Vᵀ * V = diagonal v) :
    (U ⊗ₖ V)ᵀ * (U ⊗ₖ V) = diagonal (pairWeight u v) := by
  rw [show (U ⊗ₖ V)ᵀ = Uᵀ ⊗ₖ Vᵀ from rfl, ← mul_kronecker_mul, h, g,
    diagonal_kronecker_diagonal]
  rfl

end

set_option synthInstance.maxSize 1024

theorem tensor_gram : orbitBasisᵀ * orbitBasis = diagonal tensorWeight :=
  kron_gram (kron_gram (slot_gram 1 2) (slot_gram 2 1))
    (kron_gram (kron_gram (slot_gram 1 5) (slot_gram 5 2)) (slot_gram 7 1))

theorem tensor_intertwines (z : ℝ) (s : Bool) :
    ambient z s * orbitBasis = orbitBasis * canonical z s := by
  simp only [ambient, orbitBasis, canonical, ← mul_kronecker_mul, slot_intertwines]

end JSR.Model
