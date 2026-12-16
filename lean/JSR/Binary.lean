import JSR.BinaryPositive
import JSR.BinaryBounds

/-! # Binary pairs with the same joint spectral radius and all product radii -/

noncomputable section
open Matrix Finset

namespace JSR
namespace Binary

variable {d ℓ : ℕ}

theorem large_prime (V : Bool → Fin d → List (Fin d)) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ 2 < ℓ ∧ ∀ s i, (V s i).length < ℓ := by
  let f : Bool × Fin d → ℕ := fun a => (V a.1 a.2).length
  obtain ⟨ℓ, hℓ, hp⟩ := Nat.exists_infinite_primes (univ.sup f + 3)
  refine ⟨ℓ, hp, by omega, fun s i => ?_⟩
  have h : (V s i).length ≤ univ.sup f := le_sup (f := f) (mem_univ (s,i))
  omega

variable [NeZero ℓ] (e : (Fin d × ZMod ℓ) ≃ Fin (d * ℓ))

def numberedLift (V : Fin d → List (Fin d)) : Mat (d * ℓ) ℤ :=
  reindex e e (lift ℓ V)

theorem lift_covers (V : Fin d → List (Fin d)) :
    Covers (fun i => (e.symm i).1) (numberedLift e V) (counts V) := by
  refine ⟨fun _ _ => row_nonneg _ _ _, fun i j => ?_⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [numberedLift, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
    lift, of_apply, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
  exact row_sum _ _ _

theorem numberedLift_positive (V : Bool → Fin d → List (Fin d))
    (hp : ℓ.Prime) (hlen : ∀ s i, (V s i).length < ℓ)
    (hnum : ∀ s i j, 2 ≤ (V s i).count j) (w : List Bool) (hw : ℓ - 1 ≤ w.length) :
    StrictlyPositive (intProd (fun s => numberedLift e (V s)) w) := by
  have he : intProd (fun s => numberedLift e (V s)) w =
      reindexAlgEquiv ℤ ℤ e (intProd (fun s => lift ℓ (V s)) w) := by
    rw [intProd, intProd, map_list_prod, List.map_reverse, List.map_map]
    rfl
  rw [he]
  exact fun i j => lift_positive V hp hlen hnum w hw (e.symm i) (e.symm j)

omit [NeZero ℓ] in
theorem pair (hd : 0 < d) (A : Bool → Mat d ℤ)
    (hf : ∀ s, Factors (A s)) (ha : ∀ s i j, 2 ≤ A s i j)
    (hdet : ∀ s, (A s).det = 1) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ 2 < ℓ ∧ ∃ B : Bool → Mat (d * ℓ) ℤ,
      (∀ s i j, B s i j = 0 ∨ B s i j = 1) ∧ (∀ s, (B s).det = 1) ∧
      (∀ w : List Bool, ℓ - 1 ≤ w.length → StrictlyPositive (intProd B w)) ∧
      jsr (asReal B) = jsr (asReal A) ∧
      ∀ w : List Bool, rationalRadius ((intProd B w).map (Int.castRingHom ℚ)) =
        rationalRadius ((intProd A w).map (Int.castRingHom ℚ)) := by
  choose V hc hv using fun s => (hf s).words
  obtain ⟨ℓ,hp,hℓ,hlen⟩ := large_prime V
  let _ : NeZero ℓ := ⟨hp.ne_zero⟩
  let e : (Fin d × ZMod ℓ) ≃ Fin (d * ℓ) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, ZMod.card])
  let B := fun s => numberedLift e (V s)
  let f := fun i => (e.symm i).1
  have hs : Function.Surjective f := fun i => ⟨e (i,0), by simp [f]⟩
  have hcov (s : Bool) : Covers f (B s) (A s) := by
    rw [← hc]
    exact lift_covers e (V s)
  have hnum (s : Bool) (i j : Fin d) : 2 ≤ (V s i).count j := by
    have h : (2 : ℤ) ≤ counts (V s) i j := by rw [hc]; exact ha _ _ _
    exact_mod_cast (show (2 : ℤ) ≤ (V s i).count j from h)
  refine ⟨ℓ, hp, hℓ, B, ?_, ?_, numberedLift_positive e V hp hlen hnum, Covers.jsr hs hcov,
    fun w => Covers.radius hs (Covers.intProd hcov w) (Nat.mul_pos hd hp.pos) hd⟩
  · exact fun s i j => row_binary _ (hlen s (e.symm i).1) (e.symm i).2 (e.symm j)
  · intro s
    rw [show B s = reindex e e (lift ℓ (V s)) from rfl, det_reindex_self, hv, hdet, one_pow]

end Binary

/-- Corollary on binary matrices. The two lifts have the same spectral
radius for every word as the evaluated polynomial matrices. -/
theorem binary_pair {c : ℕ} (hc : 0 < c) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ 2 < ℓ ∧ ∃ B : Bool → Mat (dim * ℓ) ℤ,
      (∀ s i j, B s i j = 0 ∨ B s i j = 1) ∧ (∀ s, (B s).det = 1) ∧
      (∀ w : List Bool, ℓ - 1 ≤ w.length → StrictlyPositive (intProd B w)) ∧
      jsr (asReal B) = phi (196418 * (c : ℝ)) ^ 27 ∧
      Transcendental ℚ (jsr (asReal B)) ∧
      ¬ HasFinitenessProperty (asRational B) (asRational_nonempty B) ∧
      ∀ w : List Bool, 0 < w.length →
        rationalRadius ((intProd B w).map (Int.castRingHom ℚ)) ^ (1 / (w.length : ℝ)) =
          rationalRadius ((intProd (evalPair Model.P c) w).map (Int.castRingHom ℚ)) ^
            (1 / (w.length : ℝ)) ∧
        rationalRadius ((intProd (evalPair Model.P c) w).map (Int.castRingHom ℚ)) ^
          (1 / (w.length : ℝ)) < phi (196418 * (c : ℝ)) ^ 27 := by
  have hd : 0 < dim := by decide
  obtain ⟨ℓ, hp, hℓ, B, hb, hdet, hpos, he, hw⟩ :=
    Binary.pair hd (evalPair Model.P c) (Binary.factors_P hc) (Binary.P_ge_two hc)
      (det_evalPair _ Model.det_P _)
  have ht : Transcendental ℚ (jsr (asReal (evalPair Model.P c))) := by
    rw [Model.formula hc]
    exact target_transcendental hc
  refine ⟨ℓ, hp, hℓ, B, hb, hdet, hpos, he.trans (Model.formula hc), he ▸ ht, ?_,
    fun w h => ⟨by rw [hw], ?_⟩⟩
  · apply not_finiteness_of_transcendental (Nat.mul_pos hd hp.pos)
    rw [rationalJSR_asRational, he]
    exact ht
  · exact (product_strict hd _ ht h).trans_eq (Model.formula hc)

end JSR
