import JSR.Main
import JSR.RelationsClasses

/-! # The infinite family indexed by parameters congruent to two modulo five -/

noncomputable section
namespace JSR.Relations

open Finset Function

def family (n : ℕ) : Bool → Mat dim ℤ := evalPair Model.P (5 * n + 2)

def familyValue (n : ℕ) : ℝ := jsr (asReal (family n))

theorem family_value (n : ℕ) : familyValue n = targetValue (5 * n + 2) :=
  Model.formula (by omega : 0 < 5 * n + 2)

theorem family_pos (n : ℕ) : 0 < familyValue n := by
  rw [family_value]
  exact target_pos (by omega)

/-- Independence modulo nonzero algebraic numbers on all finite subsets of ℕ. -/
def InfiniteIndependence : Prop :=
  ∀ (s : Finset ℕ) (e : ℕ → ℤ), IsAlgebraic ℚ (∏ i ∈ s, familyValue i ^ e i) →
    ∀ i ∈ s, e i = 0

theorem infinite_of_independence (hind : Independence) :
    InfiniteIndependence := by
  intro s e h i hi
  let c : s → ℕ := fun j => 5 * (j : ℕ) + 2
  have hc : Injective c := by
    intro a b he
    apply Subtype.ext
    unfold c at he
    omega
  have hm : ∀ a, c a % 5 = 2 := by intro a; unfold c; omega
  have he : IsAlgebraic ℚ (product c (fun j => e j)) := by
    rw [product]
    simp_rw [family_value] at h
    rwa [← prod_coe_sort (f := fun j : ℕ => targetValue (5 * j + 2) ^ e j)] at h
  exact independent_mod_five hind hc hm (fun j => e j) he ⟨i, hi⟩

theorem family_injective (h : InfiniteIndependence) : Injective familyValue := by
  intro a b he
  by_contra hab
  let e : ℕ → ℤ := fun i => if i = a then 1 else -1
  have ht : (∏ i ∈ ({a,b} : Finset ℕ), familyValue i ^ e i) = 1 := by
    rw [prod_pair hab]
    simp [e, Ne.symm hab, he, (family_pos b).ne']
  have halg : IsAlgebraic ℚ (∏ i ∈ ({a,b} : Finset ℕ), familyValue i ^ e i) := by
    rw [ht]
    exact isAlgebraic_one
  have := h _ _ halg a (by simp)
  simp [e] at this

theorem family_infinite (h : InfiniteIndependence) :
    (Set.range familyValue).Infinite := Set.infinite_range_of_injective (family_injective h)

end JSR.Relations
