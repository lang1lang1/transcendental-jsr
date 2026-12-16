import JSR.Sign
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Induction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Signed path matchings

A mask has one bit for each vertex in left-to-right order. A true bit selects
the edge from this vertex to the next. Requiring a false bit immediately after
each true bit rules out both an edge past the end and overlapping edges.
-/

namespace JSR.Path

def IsMatching (n : ℕ) (m : List Bool) : Prop :=
  m.length = n ∧ ∀ i : ℕ, m[i]? = some true → m[i + 1]? = some false

/-- Enumerate masks by whether the first vertex is isolated or matched. -/
def matchings : ℕ → Finset (List Bool)
  | 0 => {[]}
  | 1 => {[false]}
  | n + 2 =>
    (matchings (n + 1)).image (false :: ·) ∪ (matchings n).image (true :: false :: ·)

private lemma matching_free (n : ℕ) (m : List Bool) :
    IsMatching (n + 1) (false :: m) ↔ IsMatching n m := by
  simp only [IsMatching, List.length_cons, Nat.succ.injEq]
  refine and_congr_right fun _ => ⟨fun h i => h (i+1), ?_⟩
  rintro h (_ | i)
  · simp
  · exact h i

private lemma matching_edge (n : ℕ) (m : List Bool) :
    IsMatching (n + 2) (true :: false :: m) ↔ IsMatching n m := by
  rw [← matching_free n m]
  simp only [IsMatching, List.length_cons, Nat.succ.injEq]
  refine and_congr_right fun _ => ⟨fun h i => h (i+1), ?_⟩
  rintro h (_ | i)
  · simp
  · exact h i

theorem mem_matchings_iff (n : ℕ) (m : List Bool) :
    m ∈ matchings n ↔ IsMatching n m := by
  induction n using Nat.twoStepInduction generalizing m with
  | zero =>
    cases m <;> simp [IsMatching, matchings]
  | one =>
    match m with
    | [] => simp [IsMatching, matchings]
    | false :: m => rw [matching_free]; cases m <;> simp [IsMatching, matchings]
    | true :: m =>
      have h : ¬ IsMatching 1 (true :: m) := by
        rintro ⟨h, h'⟩
        have hm : m = [] := by simpa using h
        subst m
        simpa using h' 0 rfl
      simp [matchings, h]
  | more n ih ih' =>
    rw [matchings]
    match m with
    | [] | [true] => simp [IsMatching]
    | false :: m => simp [matching_free, ih']
    | true :: false :: m => simp [matching_edge, ih]
    | true :: true :: m =>
      have h : ¬ IsMatching (n + 2) (true :: true :: m) :=
        fun h => by simpa using h.2 0 rfl
      simp [h]

variable {R : Type*} [CommRing R]

/-- Weight each isolated vertex by `z` and each edge by `-t` times the two signs. -/
def weight (z t : R) : List Bool → List Bool → R
  | [], [] => 1
  | _ :: w, false :: m => z * weight z t w m
  | x :: y :: w, true :: false :: m => -(t * sign R x * sign R y) * weight z t w m
  | _, _ => 0

def partition (z t : R) (w : List Bool) : R :=
  ∑ m ∈ matchings w.length, weight z t w m

@[simp] theorem partition_nil (z t : R) : partition z t [] = 1 := by
  simp [partition, matchings, weight]

@[simp] theorem partition_singleton (z t : R) (x : Bool) : partition z t [x] = z := by
  simp [partition, matchings, weight]

theorem partition_cons_cons (z t : R) (x y : Bool) (w : List Bool) :
    partition z t (x :: y :: w) = z * partition z t (y :: w) -
      t * sign R x * sign R y * partition z t w := by
  have h : Disjoint ((matchings (w.length + 1)).image (false :: ·))
      ((matchings w.length).image (true :: false :: ·)) := by
    simp [Finset.disjoint_left]
  unfold partition
  simp only [List.length_cons]
  rw [matchings, Finset.sum_union h, Finset.sum_image, Finset.sum_image]
  · simp only [weight, ← Finset.mul_sum]
    rw [neg_mul, sub_eq_add_neg]
  · intro a _ b _ hab
    simpa using hab
  · intro a _ b _ hab
    simpa using hab

/-- The matching polynomial in the edge parameter. -/
def F (t : R) := partition 1 t

/-- The matching polynomial in the monomer parameter. -/
def C (z : R) := partition z 1

@[simp] theorem F_nil (t : R) : F t [] = 1 := partition_nil _ _

@[simp] theorem F_singleton (t : R) (x : Bool) : F t [x] = 1 := partition_singleton _ _ _

@[simp] theorem C_nil (z : R) : C z [] = 1 := partition_nil _ _

@[simp] theorem C_singleton (z : R) (x : Bool) : C z [x] = z := partition_singleton _ _ _

theorem F_cons_cons (t : R) (x y : Bool) (w : List Bool) :
    F t (x :: y :: w) = F t (y :: w) - t * sign R x * sign R y * F t w := by
  simp only [F, partition_cons_cons, one_mul]

theorem C_cons_cons (z : R) (x y : Bool) (w : List Bool) :
    C z (x :: y :: w) = z * C z (y :: w) - sign R x * sign R y * C z w := by
  simp only [C, partition_cons_cons, one_mul]

theorem C_eq_mul_F {K : Type*} [Field K] {z : K} (hz : z ≠ 0) (w : List Bool) :
    C z w = z ^ w.length * F (z ^ 2)⁻¹ w := by
  induction w using List.twoStepInduction with
  | nil | singleton => simp
  | cons_cons x y w ih ih' =>
    rw [C_cons_cons, ih' y, ih, F_cons_cons]
    simp only [List.length_cons, pow_succ]
    field_simp

end JSR.Path
