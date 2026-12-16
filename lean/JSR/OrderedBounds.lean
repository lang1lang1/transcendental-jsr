import JSR.OrderedLift
import JSR.NormChoice
import Mathlib.Analysis.Matrix.Normed

/-! # Row sums and the operator infinity norm of a cover

A nonnegative cover with all blocks represented preserves the infinity
norm exactly. Applying norm independence to all words and to repetitions
of a fixed product yields the two radius identities.
-/

open Matrix Finset Filter
open scoped Matrix.Norms.Operator Topology
noncomputable section
namespace JSR.Binary.Ordered

variable {d m ℓ : ℕ} {f : Fin m → Fin d} {A : Mat d ℤ} {B : Mat m ℤ}

theorem block_constant (h : Covers f B A) (v : Fin d → ℤ) :
    B *ᵥ (v ∘ f) = (A *ᵥ v) ∘ f := by
  funext i
  simp only [mulVec, dotProduct, Function.comp_apply, ← h.2, sum_mul]
  rw [sum_comm]
  simp [ite_mul, sum_ite_eq]

theorem row_sums (h : Covers f B A) (i : Fin m) :
    ∑ k, B i k = ∑ j, A (f i) j := by
  simpa [mulVec, dotProduct] using congrFun (block_constant h (fun _ => 1)) i

private theorem nnnorm_sum {d : ℕ} (u : Fin d → ℤ) (hu : ∀ i, 0 ≤ u i) :
    ((∑ i, ‖(u i : ℝ)‖₊ : NNReal) : ℝ) = ((∑ i, u i : ℤ) : ℝ) := by
  rw [NNReal.coe_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Real.norm_of_nonneg (by exact_mod_cast hu i)

theorem norm_eq (hf : Function.Surjective f) (h : Covers f B A) :
    ‖B.map (Int.castRingHom ℝ)‖ = ‖A.map (Int.castRingHom ℝ)‖ := by
  have he (i : Fin m) : ∑ k, ‖(B i k : ℝ)‖₊ = ∑ j, ‖(A (f i) j : ℝ)‖₊ := by
    apply Subtype.ext
    have ha (j) : 0 ≤ A (f i) j := by
      rw [← h.2]
      exact sum_nonneg fun k _ => by split; exact h.1 i k; exact le_rfl
    exact (nnnorm_sum (fun k => B i k) (h.1 i)).trans
      ((congrArg (Int.cast : ℤ → ℝ) (row_sums h i)).trans
        (nnnorm_sum (fun j => A (f i) j) ha).symm)
  simp only [Matrix.linfty_opNorm_def, Matrix.map_apply, Int.coe_castRingHom, he]
  congr 1
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun j _ => ?_)
  · exact le_sup (f := fun x => ∑ j, ‖(A x j : ℝ)‖₊) (mem_univ (f i))
  · obtain ⟨i,rfl⟩ := hf j
    exact le_sup (f := fun x => ∑ j, ‖(A (f x) j : ℝ)‖₊) (mem_univ i)

private theorem cast_product (M : Bool → Mat d ℤ) (w : List Bool) :
    wordProd (asReal M) w = (intProd M w).map (Int.castRingHom ℝ) := by
  change _ = (Int.castRingHom ℝ).mapMatrix (intProd M w)
  rw [intProd, map_list_prod, List.map_reverse, List.map_map]
  rfl

theorem product_norm {A : Bool → Mat d ℤ} {B : Bool → Mat m ℤ}
    (hf : Function.Surjective f) (h : ∀ s, Covers f (B s) (A s)) (w : List Bool) :
    ‖wordProd (asReal B) w‖ = ‖wordProd (asReal A) w‖ := by
  rw [cast_product, cast_product]
  exact norm_eq hf (Covers.intProd h w)

private theorem limit_inf (M : Bool → Mat d ℤ) :
    Tendsto (fun n : ℕ => univ.sup' univ_nonempty (fun w : Fin n → Bool =>
      ‖wordProd (asReal M) (List.ofFn w)‖ ^ (1 / (n : ℝ)))) atTop (𝓝 (jsr (asReal M))) :=
  tendsto_max_root_equiv (asReal M) (LinearEquiv.refl ℝ (Mat d ℝ))

theorem radius_eq {A : Bool → Mat d ℤ} {B : Bool → Mat m ℤ}
    (hf : Function.Surjective f) (h : ∀ s, Covers f (B s) (A s)) :
    jsr (asReal B) = jsr (asReal A) := by
  have hl := limit_inf B
  simp_rw [product_norm hf h] at hl
  exact tendsto_nhds_unique hl (limit_inf A)

theorem word_radius_eq (hd : 0 < d) (hm : 0 < m) (hf : Function.Surjective f)
    (h : Covers f B A) :
    rationalRadius (B.map (Int.castRingHom ℚ)) = rationalRadius (A.map (Int.castRingHom ℚ)) := by
  rw [← jsr_const_int hm, ← jsr_const_int hd]
  exact radius_eq hf (fun _ => h)

end JSR.Binary.Ordered
