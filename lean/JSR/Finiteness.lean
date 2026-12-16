import JSR.Problem
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Transcendental joint spectral radii and the finiteness property

Compute the spectral radius of a rational matrix after extending scalars
to the complex numbers. It is the modulus of a root of the original
characteristic polynomial, so every positive integral root is algebraic.
-/

noncomputable section
open Polynomial
open scoped Matrix.Norms.L2Operator
namespace JSR

variable {d : ℕ}

def rationalRadius (A : Mat d ℚ) : ℝ :=
  (spectralRadius ℂ (A.map (algebraMap ℚ ℂ))).toReal

theorem algebraic_norm {z : ℂ} (hz : IsAlgebraic ℚ z) : IsAlgebraic ℚ ‖z‖ := by
  have hc : IsAlgebraic ℚ (starRingEnd ℂ z) := hz.algHom (starRingEnd ℂ).toRatAlgHom
  have hm := hz.mul hc
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hm
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  exact (isAlgebraic_algHom_iff Complex.ofRealHom.toRatAlgHom
    Complex.ofReal_injective).mp hm

theorem algebraic_rationalRadius (hd : 0 < d) (A : Mat d ℚ) :
    IsAlgebraic ℚ (rationalRadius A) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨z, hz, he⟩ :=
    spectrum.exists_nnnorm_eq_spectralRadius (A.map (algebraMap ℚ ℂ))
  rw [rationalRadius, ← he, ENNReal.coe_toReal, coe_nnnorm]
  apply algebraic_norm
  refine ⟨A.charpoly, A.charpoly_monic.ne_zero, ?_⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, IsRoot, eval_map] at hz
  exact hz

theorem algebraic_rationalRadius_root (hd : 0 < d) (A : Mat d ℚ) {n : ℕ} (hn : 0 < n) :
    IsAlgebraic ℚ (rationalRadius A ^ (1 / (n : ℝ))) := by
  apply IsAlgebraic.of_pow hn
  rw [one_div, Real.rpow_inv_natCast_pow
    (show 0 ≤ rationalRadius A from ENNReal.toReal_nonneg) hn.ne']
  exact algebraic_rationalRadius hd A

def rationalWordProd {S : Finset (Mat d ℚ)} (w : List S) : Mat d ℚ :=
  (w.map Subtype.val).reverse.prod

theorem rationalWordProd_map {S : Finset (Mat d ℚ)} (w : List S) :
    (rationalWordProd w).map (fun q : ℚ => (q : ℝ)) =
      wordProd (fun a : S => a.val.map (fun q : ℚ => (q : ℝ))) w := by
  change (Rat.castHom ℝ).mapMatrix (rationalWordProd w) = _
  rw [rationalWordProd, map_list_prod, List.map_reverse, List.map_map]
  rfl

/-- The joint spectral radius is attained by a nonempty product. -/
def HasFinitenessProperty (S : Finset (Mat d ℚ)) (h : S.Nonempty) : Prop :=
  ∃ w : List S, 0 < w.length ∧
    rationalRadius (rationalWordProd w) ^ (1 / (w.length : ℝ)) = rationalJSR S h

theorem not_finiteness_of_transcendental (hd : 0 < d) {S : Finset (Mat d ℚ)}
    {h : S.Nonempty} (ht : Transcendental ℚ (rationalJSR S h)) :
    ¬ HasFinitenessProperty S h := by
  rintro ⟨w, hw, he⟩
  apply ht
  rw [← he]
  exact algebraic_rationalRadius_root hd _ hw

theorem not_finiteness_of_path (ht : PathTheorem) :
    ∃ P : Bool → Mat dim ℤ[X], (∀ s, (P s).det = 1) ∧
      ∀ c : ℕ, 0 < c → (∀ s, StrictlyPositive (evalPair P c s)) ∧
        ¬ HasFinitenessProperty (asRational (evalPair P c)) (asRational_nonempty _) := by
  obtain ⟨P, hd, hP⟩ := ht
  refine ⟨P, hd, fun c hc => ⟨(hP c hc).1, ?_⟩⟩
  apply not_finiteness_of_transcendental (by decide)
  rw [rationalJSR_asRational]
  exact (hP c hc).2.2

theorem finiteness_counterexample_of_counterexample (ht : Counterexample) :
    ∃ (d : ℕ), 0 < d ∧ ∃ (S : Finset (Mat d ℚ)) (h : S.Nonempty),
      ¬ HasFinitenessProperty S h := by
  obtain ⟨d, hd, S, h, hs⟩ := ht
  exact ⟨d, hd, S, h, not_finiteness_of_transcendental hd hs⟩

end JSR
