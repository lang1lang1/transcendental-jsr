import JSR.ProductBound

/-! # Explicit statements in the notation of the public question -/

open Function Filter Finset Polynomial
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
namespace JSR

namespace Path

open JSR.Gap

variable {p : ℕ} {x : Seq} {t : ℝ}

/-- The local constraints are equivalent to vanishing through order seven. -/
theorem admissible_iff_vanishing (hp : 0 < p) (hx : Periodic x (p : ℤ)) :
    Admissible x ↔ ∀ k, 1 ≤ k → k ≤ 7 → S x p k = 0 := by
  obtain ⟨ha,hb⟩ := classify_period hp hx (high hp (periodic_edges hx))
  refine ⟨ha, fun hz => (delta_zero_iff hp hx).mp (le_antisymm ?_ (delta_nonneg _ _))⟩
  rcases hb with ⟨k,hk,hk',_,hle⟩ | ⟨_,hle⟩
  · rw [hz _ hk (by omega)] at hle
    norm_num at hle
  · simpa [hz 7 (by decide) le_rfl] using hle

theorem polybound (hp : 0 < p) (hx : Periodic x (p : ℤ)) (ht : 0 < t)
    (ht' : t ≤ 1 / 2^35) :
    delta x p * t^7 ≤ ∑ k ∈ Icc 1 7, t ^ k * (S x p k : ℝ) := by
  rw [← sum_poly]
  exact (poly_estimate t ht ht' x p hp hx).1

end Path

variable {d : ℕ}

theorem card_two (hd : 0 < d) (A : Bool → Mat d ℤ)
    (ht : Transcendental ℚ (jsr (asReal A))) : (asRational A).card = 2 := by
  have hne : A false ≠ A true := by
    intro he
    have h : A = fun _ => A true := by funext b; cases b <;> simp [he]
    apply ht
    rw [h, jsr_const_int hd]
    exact algebraic_rationalRadius hd _
  have hi : Injective (fun s => (A s).map (fun x : ℤ => (x : ℚ))) := by
    intro s t h
    have he : A s = A t := by
      ext i j
      have := congrArg (fun M : Mat d ℚ => M i j) h
      exact_mod_cast (show ((A s i j : ℤ) : ℚ) = (A t i j : ℤ) from this)
    cases s <;> cases t <;> first | rfl | exact (hne he).elim | exact (hne he.symm).elim
  rw [asRational, card_image_of_injective _ hi, card_univ, Fintype.card_bool]

/-- The same polynomial witness works for all positive integer inputs. -/
theorem polynomial_pair :
    ∃ P : Bool → Matrix (Fin 2239488) (Fin 2239488) ℤ[X],
      (∀ s, (P s).det = 1) ∧ ∀ c : ℕ, 0 < c →
      (∀ s i j, 0 < Polynomial.eval (c : ℤ) (P s i j)) ∧
      (∀ s, (evalPair P c s).det = 1) ∧
      jsr (asReal (evalPair P c)) = phi (196418 * (c : ℝ)) ^ 27 ∧
      Transcendental ℚ (jsr (asReal (evalPair P c))) := by
  refine ⟨Model.P,Model.det_P,fun c hc =>
    ⟨Model.pos_P hc,det_evalPair _ Model.det_P c,Model.formula hc,?_⟩⟩
  change Transcendental ℚ (jsr (asReal (evalPair Model.P c)))
  rw [Model.formula hc]
  exact target_transcendental hc

/-- A two-element rational set and its literal norm limit. Each product is
written in order of application, so the last letter acts on the left. -/
theorem op00163_limit :
    ∃ (S : Finset (Matrix (Fin 2239488) (Fin 2239488) ℚ)) (h : S.Nonempty),
      letI : Nonempty S := h.to_subtype
      S.card = 2 ∧
      (∀ M ∈ S, M.det = 1 ∧ ∀ i j, ∃ n : ℕ, 0 < n ∧ M i j = (n : ℚ)) ∧
      ∃ r : ℝ, Tendsto (fun n : ℕ => univ.sup' univ_nonempty
        (fun w : Fin n → S =>
          ‖((List.ofFn w).map (fun M => M.val.map (fun q : ℚ => (q : ℝ)))).reverse.prod‖ ^
            (1 / (n : ℝ)))) atTop (𝓝 r) ∧
        r = phi 196418 ^ 27 ∧ Transcendental ℚ r ∧
        ∀ q : ℤ[X], q ≠ 0 → aeval r q ≠ 0 := by
  obtain ⟨A,hp,hd,he,ht⟩ := integer_pair
  refine ⟨asRational A, asRational_nonempty A, ?_⟩
  let : Nonempty (asRational A) := (asRational_nonempty A).to_subtype
  refine ⟨card_two (by decide) A ht, ?_, jsr (asReal A), ?_, he, ht,
    fun q hq h => (transcendental_iff_no_int_root _).mp ht ⟨q,hq,h⟩⟩
  · intro M h
    obtain ⟨s,_,rfl⟩ := mem_image.mp h
    constructor
    · change ((Int.castRingHom ℚ).mapMatrix (A s)).det = 1
      rw [← RingHom.map_det,hd,map_one]
    · intro i j
      have h' := hp s i j
      refine ⟨(A s i j).toNat, by omega, ?_⟩
      change ((A s i j : ℤ) : ℚ) = _
      exact_mod_cast (Int.toNat_of_nonneg h'.le).symm
  · rw [← rationalJSR_asRational A]
    exact tendsto_max_root (fun a : asRational A => a.val.map (fun q : ℚ => (q : ℝ)))

end JSR
