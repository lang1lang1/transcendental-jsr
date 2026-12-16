import JSR.Relations

/-!
# Multiplicative relations within and between intersecting orbits

The minimum is taken among parameters in the given finite family. A parameter
may occur more than once, and its orbit need not be minimal in the ambient
set of all positive integers.
-/

noncomputable section
namespace JSR.Relations

open Function Finset
open scoped Classical

variable {ι : Type} {c : ι → ℕ}

def Separate (c : ι → ℕ) : Prop := Pairwise fun i j => ¬ Meet (c i) (c j)

def product [Fintype ι] (c : ι → ℕ) (n : ι → ℤ) : ℝ :=
  ∏ i, targetValue (c i) ^ n i

def Independence : Prop :=
  ∀ {ι : Type} [Fintype ι] (c : ι → ℕ), (∀ i, 0 < c i) → Separate c →
    ∀ n : ι → ℤ, IsAlgebraic ℚ (product c n) → ∀ i, n i = 0

theorem product_pos [Fintype ι] (hc : ∀ i, 0 < c i) (n : ι → ℤ) :
    0 < product c n := prod_pos fun i _ => zpow_pos (target_pos (hc i)) _

def inClass (c : ι → ℕ) (i : ι) (a : ℕ) : Prop :=
  (∃ j, c j = a) ∧ Meet a (c i)

lemma inClass_self (c : ι → ℕ) (i : ι) : ∃ a, inClass c i a :=
  ⟨c i, ⟨i, rfl⟩, Meet.refl _⟩

def classMin (c : ι → ℕ) (i : ι) : ℕ := Nat.find (inClass_self c i)

theorem classMin_in (c : ι → ℕ) (i : ι) : inClass c i (classMin c i) :=
  Nat.find_spec (inClass_self c i)

theorem classMin_le (c : ι → ℕ) (i : ι) : classMin c i ≤ c i :=
  Nat.find_min' (inClass_self c i) (show inClass c i (c i) from ⟨⟨i, rfl⟩, Meet.refl _⟩)

theorem classMin_pos (hc : ∀ i, 0 < c i) (i : ι) : 0 < classMin c i := by
  obtain ⟨j,hj⟩ := (classMin_in c i).1
  exact hj ▸ hc j

theorem classMin_eq_iff (c : ι → ℕ) (i j : ι) :
    classMin c i = classMin c j ↔ Meet (c i) (c j) := by
  have h (a b : ι) (hab : Meet (c a) (c b)) : classMin c a ≤ classMin c b :=
    Nat.find_min' (inClass_self c a) (show inClass c a (classMin c b) from
      ⟨(classMin_in c b).1, (classMin_in c b).2.trans hab.symm⟩)
  constructor
  · intro he
    have hi := (classMin_in c i).2
    rw [he] at hi
    exact hi.symm.trans (classMin_in c j).2
  · intro hm
    exact (h i j hm).antisymm (h j i hm.symm)

lemma hit (c : ι → ℕ) (i : ι) : ∃ n, T^[n] (classMin c i) = c i :=
  (classMin_in c i).2.iterate_of_le (classMin_le c i)

def height (c : ι → ℕ) (i : ι) := Nat.find (hit c i)

theorem iterate_height (c : ι → ℕ) (i : ι) :
    T^[height c i] (classMin c i) = c i := Nat.find_spec (hit c i)

theorem height_unique (hc : ∀ i, 0 < c i) (i : ι) (n : ℕ)
    (hn : T^[n] (classMin c i) = c i) : n = height c i :=
  (iterate_strictMono (classMin_pos hc i)).injective (hn.trans (iterate_height c i).symm)

theorem target_height (hc : ∀ i, 0 < c i) (i : ι) :
    targetValue (c i) = targetValue (classMin c i) ^ (3 ^ height c i) := by
  rw [← target_iterate (classMin_pos hc i), iterate_height]

variable [Fintype ι]

def minima (c : ι → ℕ) := univ.image (classMin c)

theorem minima_pos (hc : ∀ i, 0 < c i) (a : minima c) : 0 < (a : ℕ) := by
  obtain ⟨i,_,hi⟩ := mem_image.mp a.property
  exact hi ▸ classMin_pos hc i

theorem minima_separate (c : ι → ℕ) : Separate (fun a : minima c => (a : ℕ)) := by
  intro a b hab he
  obtain ⟨i,_,hi⟩ := mem_image.mp a.property
  obtain ⟨j,_,hj⟩ := mem_image.mp b.property
  have hm : Meet (classMin c i) (classMin c j) := by rw [hi, hj]; exact he
  have heq := (classMin_eq_iff c i j).mpr
    ((classMin_in c i).2.symm.trans (hm.trans (classMin_in c j).2))
  exact hab (Subtype.ext (hi.symm.trans (heq.trans hj)))

def classSum (c : ι → ℕ) (n : ι → ℤ) (a : ℕ) : ℤ :=
  ∑ i ∈ univ with classMin c i = a, 3 ^ height c i * n i

omit [Fintype ι] in
lemma product_zpow {v : ℝ} (hv : 0 < v) (s : Finset ι) (n : ι → ℤ) :
    (∏ i ∈ s, v ^ n i) = v ^ (∑ i ∈ s, n i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [prod_insert ha, sum_insert ha, zpow_add₀ hv.ne', ih]

theorem product_classes (hc : ∀ i, 0 < c i) (n : ι → ℤ) :
    product c n = product (fun a : minima c => (a : ℕ)) (fun a => classSum c n a) := by
  unfold product
  rw [← prod_fiberwise_of_maps_to (t := minima c) (g := classMin c)
      (fun i _ => mem_image_of_mem _ (mem_univ i)),
    prod_coe_sort (f := fun a : ℕ => targetValue a ^ classSum c n a)]
  refine prod_congr rfl fun a ha => ?_
  have ha' := target_pos (minima_pos hc ⟨a,ha⟩)
  rw [classSum, ← product_zpow ha']
  refine prod_congr rfl fun i hi => ?_
  rw [target_height hc i, (mem_filter.mp hi).2, zpow_mul]
  norm_cast

/-- The class equations even imply that the product is equal to one. -/
theorem product_eq_one (hc : ∀ i, 0 < c i) (n : ι → ℤ)
    (he : ∀ a ∈ minima c, classSum c n a = 0) : product c n = 1 := by
  rw [product_classes hc, product]
  exact prod_eq_one fun i _ => by rw [he i i.property, zpow_zero]

theorem classification (hind : Independence) (hc : ∀ i, 0 < c i) (n : ι → ℤ) :
    IsAlgebraic ℚ (product c n) ↔ ∀ a ∈ minima c, classSum c n a = 0 := by
  constructor
  · intro h a ha
    rw [product_classes hc] at h
    exact hind _ (minima_pos hc) (minima_separate c) _ h ⟨a,ha⟩
  · intro h
    rw [product_eq_one hc n h]
    exact isAlgebraic_one

omit [Fintype ι] in
theorem separate_mod_five (hi : Injective c) (hm : ∀ i, c i % 5 = 2) : Separate c := by
  intro i j hij h
  exact hij (hi (mod_five_distinct (hm i) (hm j) h))

theorem independent_mod_five (hind : Independence) (hi : Injective c) (hm : ∀ i, c i % 5 = 2)
    (n : ι → ℤ) (h : IsAlgebraic ℚ (product c n)) : ∀ i, n i = 0 := by
  have hc (i : ι) : 0 < c i := by have := hm i; omega
  exact hind c hc (separate_mod_five hi hm) n h

end JSR.Relations
