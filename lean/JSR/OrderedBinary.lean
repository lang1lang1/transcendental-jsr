import JSR.PaperProof
import JSR.OrderedFourier
import JSR.OrderedShears
import JSR.OrderedBounds
import JSR.OrderedPositive
import JSR.PeriodicRadius

/-! # The binary pair from increasing row substitutions

Every factorization into the allowed elementary matrices works. After
choosing such a factorization, the row words are determined, and every odd
prime larger than their lengths gives the asserted pair.
-/

open Matrix Polynomial
noncomputable section
namespace JSR.Binary.Ordered

variable {d ℓ c : ℕ}

/-- No choice of ordering remains once the factor lists and modulus are given. -/
def pair (ℓ : ℕ) [NeZero ℓ] (L : Bool → List (Mat d ℤ)) : Bool → Mat (d * ℓ) ℤ :=
  fun s => B ℓ (words (L s))

theorem realization [NeZero ℓ] (hd : 0 < d) (A : Bool → Mat d ℤ)
    (L : Bool → List (Mat d ℤ)) (hv : ∀ s, Valid (L s)) (he : ∀ s, (L s).prod = A s)
    (hdet : ∀ s, (A s).det = 1) (ha : ∀ s i j, 2 ≤ A s i j)
    (hp : ℓ.Prime) (hℓ : 2 < ℓ) (hlen : ∀ s i, (words (L s) i).length < ℓ) :
    let M := pair ℓ L
    (∀ s i j, M s i j = 0 ∨ M s i j = 1) ∧ (∀ s, (M s).det = 1) ∧
    (∀ w : List Bool, ℓ - 1 ≤ w.length → StrictlyPositive (intProd M w)) ∧
    jsr (asReal M) = jsr (asReal A) ∧
    ∀ w : List Bool, rationalRadius ((intProd M w).map (Int.castRingHom ℚ)) =
      rationalRadius ((intProd A w).map (Int.castRingHom ℚ)) := by
  let V := fun s => words (L s)
  let e := (reverseResidue d ℓ).trans (numbering d ℓ)
  let f := fun i => (e.symm i).1
  have hs : Function.Surjective f := fun i => ⟨e (i,0), by simp [f]⟩
  have hc (s) : counts (V s) = A s := (counts_words _ (hv s)).trans (he s)
  have ht : pair ℓ L = fun s => numberedLift e (V s) := funext fun s => B_eq (V s)
  have hcov (s : Bool) : Covers f (pair ℓ L s) (A s) := by
    rw [← hc, ht]
    exact lift_covers e (V s)
  have hnum (s : Bool) (i j : Fin d) : 2 ≤ (V s i).count j := by
    have h : (2 : ℤ) ≤ counts (V s) i j := by rw [hc]; exact ha _ _ _
    exact_mod_cast (show (2 : ℤ) ≤ (V s i).count j from h)
  refine ⟨?_, ?_, ?_, radius_eq hs hcov,
    fun w => word_radius_eq hd (Nat.mul_pos hd hp.pos) hs (Covers.intProd hcov w)⟩
  · rw [ht]
    exact fun s i j => row_binary _ (hlen s (e.symm i).1) (e.symm i).2 (e.symm j)
  · exact fun s => det_B (V s) (hp.odd_of_ne_two (by omega))
      (position_polynomial _ (hv s) (he s) (hdet s)).2
  · exact positive V hp hlen hnum

/-- Strict nonattainment follows directly from the periodic deficit. -/
theorem strict_periodic (hc : 0 < c) (w : List Bool) (hw : 0 < w.length) :
    rationalRadius ((intProd (evalPair Model.P c) w).map (Int.castRingHom ℚ)) ^
      (1 / (w.length : ℝ)) < phi (196418 * (c : ℝ)) ^ 27 := by
  obtain ⟨x,hx,he⟩ := Path.periodic_extension w
  have hd := Paper.strict hw hx (by positivity) (Model.small_parameter hc)
  have hr := Model.periodic_radius_P hc hw hx
  rw [he] at hr
  have hu : 0 < phi (196418 * (c : ℝ)) ^ 27 := pow_pos (phi_pos (by positivity)) 27
  have hv : 0 ≤ rationalRadius ((intProd (evalPair Model.P c) w).map (Int.castRingHom ℚ)) :=
    ENNReal.toReal_nonneg
  rcases hv.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by positivity)]
    exact hu
  apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos h _) hu).mp
  rw [Real.log_rpow h, hr, Real.log_pow]
  push_cast
  exact sub_lt_self _ (div_pos hd (by positivity))

theorem exists_parameters (hc : 0 < c) :
    ∃ L : Bool → List (Mat dim ℤ), (∀ s, ∀ U ∈ L s, Ordinary U) ∧
      (∀ s, (L s).prod = evalPair Model.P c s) ∧
      ∃ ℓ : ℕ, ℓ.Prime ∧ 2 < ℓ ∧ ∀ s i, (words (L s) i).length < ℓ := by
  choose L hv he using fun s => ordinary_factorization (ordered_factors_P hc s)
  exact ⟨L, hv, he, large_prime (fun s => words (L s))⟩

/-- Corollary for the explicit row-polynomial construction at every
permitted choice of factors and prime. Existence is given by
`exists_parameters`. -/
theorem binary_pair (hc : 0 < c) (L : Bool → List (Mat dim ℤ))
    (hv : ∀ s, Valid (L s)) (he : ∀ s, (L s).prod = evalPair Model.P c s)
    (hp : ℓ.Prime) (hℓ : 2 < ℓ) (hlen : ∀ s i, (words (L s) i).length < ℓ) :
    letI : NeZero ℓ := ⟨hp.ne_zero⟩
    let M := pair ℓ L
    (∀ s, (F (words (L s))).map (Polynomial.eval 1) = evalPair Model.P c s ∧
      ∃ n : ℕ, (F (words (L s))).det = X ^ n) ∧
    (∀ s i j, M s i j = 0 ∨ M s i j = 1) ∧ (∀ s, (M s).det = 1) ∧
    (∀ w : List Bool, ℓ - 1 ≤ w.length → StrictlyPositive (intProd M w)) ∧
    jsr (asReal M) = phi (196418 * (c : ℝ)) ^ 27 ∧
    Transcendental ℚ (jsr (asReal M)) ∧
    ¬ HasFinitenessProperty (asRational M) (asRational_nonempty M) ∧
    ∀ w : List Bool, 0 < w.length →
      rationalRadius ((intProd M w).map (Int.castRingHom ℚ)) ^ (1 / (w.length : ℝ)) =
        rationalRadius ((intProd (evalPair Model.P c) w).map (Int.castRingHom ℚ)) ^
          (1 / (w.length : ℝ)) ∧
      rationalRadius ((intProd (evalPair Model.P c) w).map (Int.castRingHom ℚ)) ^
        (1 / (w.length : ℝ)) < phi (196418 * (c : ℝ)) ^ 27 := by
  let _ : NeZero ℓ := ⟨hp.ne_zero⟩
  have hd : 0 < dim := by decide
  have hdet := det_evalPair _ Model.det_P c
  obtain ⟨hb,hm,hpos,hj,hw⟩ := realization hd _ L hv he hdet (P_ge_two hc) hp hℓ hlen
  have hj' := hj.trans (Paper.formula hc)
  have ht : Transcendental ℚ (jsr (asReal (pair ℓ L))) := by
    rw [hj']
    exact target_transcendental hc
  refine ⟨fun s => position_polynomial _ (hv s) (he s) (hdet s),
    hb, hm, hpos, hj', ht, ?_, fun w h => ⟨by rw [hw], strict_periodic hc w h⟩⟩
  apply not_finiteness_of_transcendental (Nat.mul_pos hd hp.pos)
  rw [rationalJSR_asRational]
  exact ht

/-- An unconditional existential form retaining the factorization,
the chosen prime and the identity of the two lifted matrices. -/
theorem exists_binary_pair (hc : 0 < c) :
    ∃ L : Bool → List (Mat dim ℤ), (∀ s, ∀ U ∈ L s, Ordinary U) ∧
      (∀ s, (L s).prod = evalPair Model.P c s) ∧
      ∃ (ℓ : ℕ) (hp : ℓ.Prime), 2 < ℓ ∧ (∀ s i, (words (L s) i).length < ℓ) ∧
        letI : NeZero ℓ := ⟨hp.ne_zero⟩
        let M := pair ℓ L
        (∀ s i j, M s i j = 0 ∨ M s i j = 1) ∧ (∀ s, (M s).det = 1) ∧
        (∀ w : List Bool, ℓ - 1 ≤ w.length → StrictlyPositive (intProd M w)) ∧
        jsr (asReal M) = phi (196418 * (c : ℝ)) ^ 27 ∧
        Transcendental ℚ (jsr (asReal M)) ∧
        ¬ HasFinitenessProperty (asRational M) (asRational_nonempty M) ∧
        ∀ w : List Bool, 0 < w.length →
          rationalRadius ((intProd M w).map (Int.castRingHom ℚ)) ^ (1 / (w.length : ℝ)) =
            rationalRadius ((intProd (evalPair Model.P c) w).map (Int.castRingHom ℚ)) ^
              (1 / (w.length : ℝ)) ∧
          rationalRadius ((intProd (evalPair Model.P c) w).map (Int.castRingHom ℚ)) ^
            (1 / (w.length : ℝ)) < phi (196418 * (c : ℝ)) ^ 27 := by
  obtain ⟨L,hv,he,ℓ,hp,hℓ,hlen⟩ := exists_parameters hc
  have h : ∀ s, Valid (L s) := fun s U hu => (hv s U hu).factor
  exact ⟨L,hv,he,ℓ,hp,hℓ,hlen,(binary_pair hc L h he hp hℓ hlen).2⟩

end JSR.Binary.Ordered
