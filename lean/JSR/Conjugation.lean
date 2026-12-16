import JSR.Canonical
import JSR.Construction
import JSR.Similarity

/-! A single change of basis for both signs in the full matrix family. -/

open Matrix
open scoped Kronecker
noncomputable section
namespace JSR.Model

theorem unit_W (n : ℕ) : IsUnit (W ℝ ^ n) := by
  rw [isUnit_iff_isUnit_det, det_pow, det_W, one_pow]
  exact isUnit_one

/-- The scalar normalizing the rotation cancels in conjugation. -/
def coord (n : ℕ) : Two ℝ := ↑((unit_W n).unit⁻¹) * changeBasis ℝ

theorem coord_isUnit (n : ℕ) : IsUnit (coord n) := by
  apply IsUnit.mul (Units.isUnit _)
  rw [isUnit_iff_isUnit_det, det_changeBasis]
  norm_num

theorem coord_eq (n : ℕ) : W ℝ ^ n * coord n = changeBasis ℝ := by
  rw [coord, ← mul_assoc, show W ℝ ^ n * (↑(unit_W n).unit⁻¹ : Two ℝ) = 1 from
    (unit_W n).unit.val_inv, one_mul]

theorem coord_succ (n : ℕ) : W ℝ * coord (n + 1) = coord n := by
  apply (unit_W n).mul_right_inj.mp
  rw [← mul_assoc, ← pow_succ, coord_eq, coord_eq]

theorem coord_wrap {n : ℕ} (hn : n < 7) (c : ℝ) (s : Bool) :
    wrap (n+1) c s * coord 0 = coord n * Path.M (196418 * c) s := by
  have he : coord 0 = changeBasis ℝ := by simpa using coord_eq 0
  apply (unit_W n).mul_right_inj.mp
  rw [he, ← mul_assoc, ← mul_assoc, coord_eq]
  exact wrap_intertwine (Nat.succ_pos n) hn c s

theorem slot_intertwine {n : ℕ} (hn : n < 7) (c : ℝ) (s : Bool) (i : Fin (n+1)) :
    (if i.val = 0 then wrap (n+1) c s else W ℝ) *
        coord (n - ((finRotate (n+1)).symm i).val) =
      coord (n - i.val) * (if i.val = 0 then Path.M (196418 * c) s else 1) := by
  by_cases hi : i = 0
  · subst i
    have h : (finRotate (n+1)).symm 0 = Fin.last n :=
      (finRotate _).symm_apply_eq.mpr finRotate_last.symm
    simp [h, coord_wrap hn]
  · have hi' := Fin.val_ne_zero_iff.mpr hi
    rw [ite_eq_right hi', ite_eq_right hi', coe_finRotate_symm_of_ne_zero hi,
      show n - (i.val - 1) = n - i.val + 1 by omega, coord_succ, mul_one]

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def SimilarPair (A B : Bool → Matrix α α ℝ) : Prop :=
  ∃ U : Matrix α α ℝ, IsUnit U ∧ ∀ s, A s * U = U * B s

theorem group_similar {n : ℕ} (hn : n < 7) (m : ℕ) (c : ℝ) :
    SimilarPair (group (n+1) m c) (canonicalGroup (n+1) m (196418 * c)) := by
  refine ⟨tensor 1 (fun i : Fin (n+1) => Sym.sym m (coord (n - i.val))),
    tensor_isUnit _ _ (fun _ => Sym.sym_isUnit m (coord_isUnit _)), ?_⟩
  intro s
  rw [group, canonicalGroup, tensor_mul, tensor_mul, one_mul, mul_one]
  congr 1
  funext i
  rw [← Sym.sym_mul, ← Sym.sym_mul, slot_intertwine hn]
  rfl

theorem SimilarPair.kron {A B : Bool → Matrix α α ℝ} {C D : Bool → Matrix β β ℝ}
    (h : SimilarPair A B) (g : SimilarPair C D) :
    SimilarPair (fun s => A s ⊗ₖ C s) (fun s => B s ⊗ₖ D s) := by
  obtain ⟨U,hu,he⟩ := h
  obtain ⟨V,hv,hf⟩ := g
  refine ⟨U ⊗ₖ V, kron_unit hu hv, fun s => ?_⟩
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, he, hf]

def canonical (z : ℝ) (s : Bool) : Matrix Index Index ℝ :=
  (canonicalGroup 1 2 z s ⊗ₖ canonicalGroup 2 1 z s) ⊗ₖ
    ((canonicalGroup 1 5 (cubic z) s ⊗ₖ canonicalGroup 5 2 (cubic z) s) ⊗ₖ
      canonicalGroup 7 1 (cubic z) s)

set_option synthInstance.maxSize 512

theorem integral_similar (c : ℝ) : SimilarPair (integral c) (canonical (196418 * c)) := by
  have h (n : ℕ) (hn : n < 7) (m : ℕ) :
      SimilarPair (group (n+1) m (gamma c)) (canonicalGroup (n+1) m (cubic (196418*c))) := by
    rw [show cubic (196418*c) = 196418 * gamma c by unfold cubic gamma; ring]
    exact group_similar hn m _
  exact ((group_similar (n := 0) (by decide) 2 c).kron
    (group_similar (n := 1) (by decide) 1 c)).kron
    (((h 0 (by decide) 5).kron (h 4 (by decide) 2)).kron (h 6 (by decide) 1))

theorem jsr_P (c : ℕ) :
    jsr (asReal (evalPair P c)) = jsr (canonical (196418 * (c : ℝ))) := by
  obtain ⟨U,hu,he⟩ := integral_similar c
  rw [funext (real_P c), jsr_reindex]
  exact jsr_similar hu he

end JSR.Model
