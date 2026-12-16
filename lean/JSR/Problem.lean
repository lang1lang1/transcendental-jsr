import JSR.Radius
import JSR.Coordinate
import Mathlib.RingTheory.Localization.Integral

/-! The question over finite sets, the path theorem and the specialization at one. -/

open Polynomial
noncomputable section
namespace JSR

abbrev Mat (d : ℕ) (R : Type*) := Matrix (Fin d) (Fin d) R

variable {d : ℕ}

/-- View a nonempty finite set as an alphabet of distinct rational matrices. -/
def rationalJSR (S : Finset (Mat d ℚ)) (h : S.Nonempty) : ℝ :=
  letI : Nonempty S := h.to_subtype
  jsr (fun a : S => a.val.map (fun x : ℚ => (x : ℝ)))

/-- OP-00163 in its integer polynomial formulation. -/
def AlgebraicityQuestion : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (S : Finset (Mat d ℚ)) (h : S.Nonempty),
    ∃ p : ℤ[X], p ≠ 0 ∧ aeval (rationalJSR S h) p = 0

def Counterexample : Prop :=
  ∃ (d : ℕ), 0 < d ∧ ∃ (S : Finset (Mat d ℚ)) (h : S.Nonempty),
    Transcendental ℚ (rationalJSR S h)

theorem transcendental_iff_no_int_root (x : ℝ) :
    Transcendental ℚ x ↔ ¬ ∃ p : ℤ[X], p ≠ 0 ∧ aeval x p = 0 := by
  exact not_congr (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).symm

theorem counterexample_iff : Counterexample ↔ ¬ AlgebraicityQuestion := by
  unfold Counterexample AlgebraicityQuestion
  simp only [transcendental_iff_no_int_root, not_forall, exists_prop]

def asRational (A : Bool → Mat d ℤ) : Finset (Mat d ℚ) :=
  Finset.univ.image fun s => (A s).map (fun x : ℤ => (x : ℚ))

theorem asRational_nonempty (A : Bool → Mat d ℤ) : (asRational A).Nonempty :=
  Finset.univ_nonempty.image _

def asReal (A : Bool → Mat d ℤ) : Bool → Mat d ℝ :=
  fun s => (A s).map (fun x : ℤ => (x : ℝ))

theorem rationalJSR_asRational (A : Bool → Mat d ℤ) :
    rationalJSR (asRational A) (asRational_nonempty A) = jsr (asReal A) := by
  let _ : Nonempty (asRational A) := (asRational_nonempty A).to_subtype
  apply jsr_range_eq
  ext M
  constructor
  · rintro ⟨⟨B, hB⟩, rfl⟩
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨s, by ext i j; simp [asReal]⟩
  · rintro ⟨s, rfl⟩
    refine ⟨⟨(A s).map (fun x : ℤ => (x : ℚ)), Finset.mem_image.mpr
      ⟨s, Finset.mem_univ s, rfl⟩⟩, ?_⟩
    ext i j
    simp [asReal]

def dim : ℕ := 2239488

def evalPair (P : Bool → Mat d ℤ[X]) (c : ℕ) : Bool → Mat d ℤ :=
  fun s => (P s).map (Polynomial.eval (c : ℤ))

def StrictlyPositive (A : Mat d ℤ) : Prop := ∀ i j, 0 < A i j

def targetValue (c : ℕ) : ℝ := phi (196418 * (c : ℝ)) ^ 27

/-- The full conclusion of thm:path. A proposition to be proved. -/
def PathTheorem : Prop :=
  ∃ P : Bool → Mat dim ℤ[X], (∀ s, (P s).det = 1) ∧
    ∀ c : ℕ, 0 < c →
      (∀ s, StrictlyPositive (evalPair P c s)) ∧
      jsr (asReal (evalPair P c)) = targetValue c ∧
      Transcendental ℚ (jsr (asReal (evalPair P c)))

/-- The analytic number theory obligation in lem:special. -/
def SpecialValues : Prop := ∀ z : ℚ, 2 < z → Transcendental ℚ (phi z)

theorem target_transcendental_of_special (hs : SpecialValues) {c : ℕ} (hc : 0 < c) :
    Transcendental ℚ (targetValue c) := by
  have h : (2 : ℚ) < 196418 * (c : ℚ) := by
    have : (1 : ℚ) ≤ c := by exact_mod_cast hc
    linarith
  have ht := hs _ h
  push_cast at ht
  exact ht.pow (by decide : 0 < 27)

theorem det_evalPair (P : Bool → Mat d ℤ[X]) (h : ∀ s, (P s).det = 1)
    (c : ℕ) (s : Bool) : (evalPair P c s).det = 1 := by
  change ((Polynomial.evalRingHom (c : ℤ)).mapMatrix (P s)).det = 1
  rw [← RingHom.map_det, h, map_one]

theorem integer_pair_of_path (h : PathTheorem) :
    ∃ A : Bool → Mat dim ℤ, (∀ s, StrictlyPositive (A s)) ∧
      (∀ s, (A s).det = 1) ∧ jsr (asReal A) = phi 196418 ^ 27 ∧
      Transcendental ℚ (jsr (asReal A)) := by
  obtain ⟨P, hd, hp⟩ := h
  obtain ⟨hpos, he, ht⟩ := hp 1 Nat.one_pos
  exact ⟨evalPair P 1, hpos, det_evalPair P hd 1, by simpa [targetValue] using he, ht⟩

theorem counterexample_of_path (h : PathTheorem) : Counterexample := by
  obtain ⟨A, _, _, _, ht⟩ := integer_pair_of_path h
  refine ⟨dim, by decide, asRational A, asRational_nonempty A, ?_⟩
  rwa [rationalJSR_asRational]

theorem negative_of_path (h : PathTheorem) : ¬ AlgebraicityQuestion :=
  counterexample_iff.mp (counterexample_of_path h)

end JSR
