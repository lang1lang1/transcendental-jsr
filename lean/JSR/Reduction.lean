import JSR.Conjugation
import JSR.Special

/-! Reduction of the arithmetic question to period positivity and the special values. -/

open Function
noncomputable section
namespace JSR

/-- The part of prop:path needed by the matrix argument. -/
def DeficitNonnegative : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 / 2 ^ 35 → ∀ (x : ℤ → Bool) (p : ℕ),
    0 < p → Periodic x (p : ℤ) → 0 ≤ Path.D t x p

namespace Model

set_option synthInstance.maxSize 512

theorem canonical_realizes {z : ℝ} (hz : 0 < z) (ht : 1 / z ^ 2 ≤ 1 / 5) :
    Path.Realizes z (canonical z) := by
  have hf : 1 / cubic z ^ 2 ≤ 1 / 5 := by
    rw [← tau_inv_sq]
    exact (tau_le_self (by positivity)).trans ht
  have h := ((canonicalGroup_entryBound 1 2 hz ht).kronecker
    (canonicalGroup_entryBound 2 1 hz ht)).kronecker
    (((canonicalGroup_entryBound 1 5 (cubic_pos hz) hf).kronecker
      (canonicalGroup_entryBound 5 2 (cubic_pos hz) hf)).kronecker
      (canonicalGroup_entryBound 7 1 (cubic_pos hz) hf))
  apply EntryBound.realizes
  unfold Path.B canonical
  simpa only [pow_one, mul_assoc] using h

theorem formula_of_nonnegative (hd : DeficitNonnegative) {c : ℕ} (hc : 0 < c) :
    jsr (asReal (evalPair P c)) = targetValue c := by
  have hz : (0 : ℝ) < 196418 * c := by positivity
  have ht : (1 : ℝ) / (196418 * c) ^ 2 ≤ 1 / 5 := (small_parameter hc).trans (by norm_num)
  rw [jsr_P]
  exact Path.jsr_eq_of_realizes hz ht (canonical_realizes hz ht)
    (hd _ (by positivity) (small_parameter hc))

end Model

/-- Conditional form of thm:path, with the period estimate as its only input. -/
theorem path_of_nonnegative (hd : DeficitNonnegative) :
    PathTheorem := by
  refine ⟨Model.P, Model.det_P, fun c hc => ⟨Model.pos_P hc, Model.formula_of_nonnegative hd hc, ?_⟩⟩
  rw [Model.formula_of_nonnegative hd hc]
  exact target_transcendental hc

theorem negative_of_nonnegative (hd : DeficitNonnegative) :
    ¬ AlgebraicityQuestion :=
  negative_of_path (path_of_nonnegative hd)

end JSR
