import JSR.Multi
import JSR.MultiHeightEnd
import JSR.Separation
import JSR.RelationsXie
import JSR.RelationsFamily

/-! # Multiplicative independence and the orbit class equations -/

open Finset Function
open scoped Classical
noncomputable section
namespace JSR.Relations

/-- Theorem on arbitrary disjoint orbits, by the multivariate auxiliary polynomial. -/
theorem independent : Independence :=
  Multi.independence Multi.impossible pairSeparation

variable {ι : Type} [Fintype ι] {c : ι → ℕ}

/-- All relations, allowing repeated indices and intersecting orbits. -/
theorem relations (hc : ∀ i, 0 < c i) (n : ι → ℤ) :
    IsAlgebraic ℚ (product c n) ↔ ∀ a ∈ minima c, classSum c n a = 0 :=
  classification independent hc n

theorem algebraic_product_eq_one (hc : ∀ i, 0 < c i) (n : ι → ℤ) :
    IsAlgebraic ℚ (product c n) ↔ product c n = 1 :=
  ⟨fun h => product_eq_one hc n ((relations hc n).mp h),
    fun h => by rw [h]; exact isAlgebraic_one⟩

/-- The partition assertion for the real place of the cubic follows from
the class equations. It holds at every positive integer parameter. -/
theorem cubic_partition : XieInput := by
  refine ⟨0, ?_⟩
  intro I inst c hc
  let u := fun i => phi (196418 * (c i : ℝ))
  have he (n : I → ℤ) : weighted u n ^ 27 = product c n := weighted_pow u n 27
  have ha (n : I → ℤ) : IsAlgebraic ℚ (weighted u n) ↔ IsAlgebraic ℚ (product c n) := by
    rw [← he]
    exact ⟨fun h => h.pow _, IsAlgebraic.of_pow (by decide)⟩
  let label := fun i => Classical.choose (classMin_in c i).1
  have hl (i : I) : c (label i) = classMin c i := Classical.choose_spec (classMin_in c i).1
  have hi (i j : I) : label i = label j ↔ classMin c i = classMin c j := by
    constructor
    · intro h
      rw [← hl,← hl j,h]
    · intro h
      unfold label
      simp only [h]
  refine ⟨label, fun i => 3 ^ height c i, fun _ => by positivity, fun n => ?_, ?_⟩
  · rw [ha, relations hc]
    push_cast
    constructor
    · intro h b
      by_cases hb : ∃ i, label i = b
      · obtain ⟨j,rfl⟩ := hb
        simp only [hi]
        exact h _ (mem_image_of_mem _ (mem_univ j))
      · push Not at hb
        simp [hb]
    · intro h a ha'
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha'
      simpa only [hi,classSum] using h (label i)
  · intro n hn
    exact ⟨27,by decide,(he n).trans ((algebraic_product_eq_one hc n).mp ((ha n).mp hn))⟩

/-- All finite subsets of the sequence indexed by 5n+2 are independent
modulo the nonzero algebraic numbers. -/
theorem infinite_independence : InfiniteIndependence :=
  infinite_of_independence independent

theorem infinite_jsrs : (Set.range familyValue).Infinite :=
  family_infinite infinite_independence

end JSR.Relations
