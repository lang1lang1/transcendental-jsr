import JSR.RelationsClasses
import JSR.Special

/-! # Exponential scales and simultaneous polynomial approximation -/

noncomputable section
open Filter Asymptotics
open scoped Classical
namespace JSR.Multi

def scale (l : ℝ) (n : ℕ) : ℝ := Real.exp (-l) ^ (3 ^ n : ℕ)

abbrev Box (ι : Type) (D : ℕ) := ι → Fin D

variable {ι : Type} [Fintype ι]

def evalBox (X : ι → ℕ → ℂ) {D : ℕ} (a : Box ι D → ℤ) (n : ℕ) : ℂ :=
  ∑ e, (a e : ℂ) * ∏ i, (X i n) ^ (e i).val

def Rigid (X : ι → ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ), 0 < D → ∀ a : Box ι D → ℤ,
    evalBox X a =O[atTop] scale (C * D) → ∀ᶠ n in atTop, evalBox X a n = 0

def Jet (l : ℝ) (x : ℕ → ℂ) (c : ℕ → ℕ → ℚ) : Prop :=
  (∀ e m, m < e → c e m = 0) ∧ (∀ e, c e e = 1) ∧
    ∀ e N : ℕ, (fun n => x n ^ e -
      ∑ m ∈ Finset.range N, (c e m : ℂ) * (scale l n : ℂ) ^ m) =O[atTop] scale (l * N)

def Free (c : ℕ → ℕ → ℚ) : Prop :=
  ∀ {J : Type} [Fintype J] (a : J → ℤ) (e s : J → ℕ),
    Function.Injective (fun j => (e j,s j)) → a ≠ 0 →
    ∃ m : ℕ, (∑ j, if s j ≤ m then (a j : ℚ) * c (e j) (m - s j) else 0) ≠ 0

def weight (l : ι → ℝ) (z : ι → ℤ) : ℝ := ∑ i, l i * (z i : ℝ)

def Minimal (l : ι → ℝ) (r : ι → ℤ) : Prop :=
  (∀ i, 0 < l i) ∧ (∀ i, r i ≠ 0) ∧ weight l r = 0 ∧
    ∀ z : ι → ℤ, weight l z = 0 → ∀ i j, z i * r j = z j * r i

/-- A nonzero minimal dependence with one free coordinate on a nonsingleton side. -/
def Impossible : Prop :=
  ∀ {ι : Type} [Fintype ι] (l : ι → ℝ) (r : ι → ℤ) (X : ι → ℕ → ℂ)
    (c : ι → ℕ → ℕ → ℚ) (k : ι),
    Minimal l r → (∃ i, i ≠ k ∧ 0 < r i * r k) → Rigid X →
    (∀ i, Jet (l i) (X i) (c i)) → Free (c k) → False


def wt {D : ℕ} (l : ι → ℝ) (e : Box ι D) : ℝ := ∑ i, l i * ((e i).val : ℝ)

def jetCoeff {D N : ℕ} (c : ι → ℕ → ℕ → ℚ) (a : Box ι D → ℤ) (m : Box ι N) : ℚ :=
  ∑ e, (a e : ℚ) * ∏ i, c i (e i).val (m i).val

def blockCoeff {D : ℕ} (l : ι → ℝ) (c : ι → ℕ → ℕ → ℚ) (a : Box ι D → ℤ)
    (N : ℕ) (w : ℝ) : ℚ :=
  ∑ m : Box ι N, if wt l m = w then jetCoeff c a m else 0

end JSR.Multi
