import Mathlib.Algebra.Ring.Periodic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Reduction to simple cycles of fifteen-letter windows

The state before a site records its preceding fourteen signs. Two visits
to the same state split a period into shorter periods, preserving the
total of every local weight. The new periods may be shorter than a state.
-/

open Function Finset
namespace JSR.Path

def vertex (x : ℤ → Bool) (i : ℤ) (k : Fin 14) : Bool := x (i - k.val - 1)

def closeWalk (x : ℤ → Bool) (s : ℤ) (q : ℕ) (r : ℤ) : Bool := x (s + r % q)

theorem periodic_closeWalk (x : ℤ → Bool) (s : ℤ) (q : ℕ) :
    Periodic (closeWalk x s q) (q : ℤ) := by
  intro i
  rw [closeWalk, closeWalk, Int.add_emod_right]

theorem closeWalk_agrees {x : ℤ → Bool} {s : ℤ} {q : ℕ}
    (hq : 0 < q) (h : vertex x s = vertex x (s + q)) (n : ℕ) (hn : n ≤ 14)
    (r : ℤ) (hr : -(n : ℤ) ≤ r) (hr' : r < q) :
    closeWalk x s q r = x (s + r) := by
  induction n generalizing r with
  | zero =>
    rw [closeWalk, Int.emod_eq_of_lt (by omega) hr']
  | succ n ih =>
    by_cases hr0 : 0 ≤ r
    · rw [closeWalk, Int.emod_eq_of_lt hr0 hr']
    have hv := congrFun h (⟨(-r - 1).toNat, by omega⟩ : Fin 14)
    simp only [vertex] at hv
    rw [show s - ↑(-r - 1).toNat - 1 = s + r by omega,
      show s + ↑q - ↑(-r - 1).toNat - 1 = s + (r + q) by omega] at hv
    rw [← periodic_closeWalk x s q r, hv]
    exact ih (by omega) _ (by omega) (by omega)

theorem repeated_vertex (x : ℤ → Bool) (p : ℕ) (hp : 2 ^ 14 < p) :
    ∃ j k : ℕ, j < k ∧ k < p ∧ vertex x j = vertex x k := by
  have hcard : Fintype.card (Fin 14 → Bool) < Fintype.card (Fin p) := by
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using hp
  obtain ⟨j, k, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin p => vertex x i.val) hcard
  rcases lt_or_gt_of_ne hne with hjk | hkj
  · exact ⟨j.val, k.val, hjk, k.isLt, he⟩
  · exact ⟨k.val, j.val, hkj, j.isLt, he.symm⟩

variable (F : (ℤ → Bool) → ℤ → ℝ)
  (hlocal : ∀ x i y j, (∀ a : ℕ, a ≤ 14 → x (i - a) = y (j - a)) → F x i = F y j)

include hlocal in
theorem sum_closeWalk {x : ℤ → Bool} {s : ℕ} {q : ℕ} (hq : 0 < q)
    (h : vertex x s = vertex x ((s : ℤ) + q)) :
    ∑ i ∈ range q, F (closeWalk x s q) i = ∑ i ∈ range q, F x (↑(s + i : ℕ)) := by
  refine sum_congr rfl fun i hi => hlocal _ _ _ _ ?_
  intro a ha
  rw [closeWalk_agrees hq h a ha _ (by omega) (by have := mem_range.mp hi; omega)]
  congr 1
  omega

include hlocal in
theorem cycles_nonneg
    (hshort : ∀ x (p : ℕ), 0 < p → p ≤ 2 ^ 14 → Periodic x (p : ℤ) →
      0 ≤ ∑ i ∈ range p, F x i)
    (x : ℤ → Bool) (p : ℕ) (hp : 0 < p) (hx : Periodic x (p : ℤ)) :
    0 ≤ ∑ i ∈ range p, F x i := by
  induction p using Nat.strong_induction_on generalizing x with
  | h p ih =>
    by_cases hs : p ≤ 2 ^ 14
    · exact hshort x p hp hs hx
    obtain ⟨j, k, hjk, hkp, he⟩ := repeated_vertex x p (by omega)
    have h₁ : vertex x j = vertex x ((j : ℤ) + (k - j : ℕ)) := by
      rw [show (j : ℤ) + (k - j : ℕ) = k by omega]
      exact he
    have h₂ : vertex x k = vertex x ((k : ℤ) + (p - k + j : ℕ)) := by
      rw [← he]
      funext a
      rw [vertex, vertex, show (k : ℤ) + (p - k + j : ℕ) - a.val - 1 =
        (j : ℤ) - a.val - 1 + p by omega, hx]
    have hfirst := ih (k - j) (by omega) _ (by omega) (periodic_closeWalk x j _)
    have hsecond := ih (p - k + j) (by omega) _ (by omega) (periodic_closeWalk x k _)
    rw [sum_closeWalk F hlocal (by omega) h₁] at hfirst
    rw [sum_closeWalk F hlocal (by omega) h₂, sum_range_add] at hsecond
    have hperiod : ∀ i : ℕ, F x (↑(k + (p - k + i) : ℕ)) = F x i := by
      intro i
      refine hlocal _ _ _ _ fun a _ => ?_
      rw [show (↑(k + (p - k + i) : ℕ) : ℤ) - a = i - (a : ℤ) + p by omega, hx]
    simp only [hperiod] at hsecond
    have hk := sum_range_add (fun i : ℕ => F x i) j (k - j)
    have hp' := sum_range_add (fun i : ℕ => F x i) k (p - k)
    rw [Nat.add_sub_of_le hjk.le] at hk
    rw [Nat.add_sub_of_le hkp.le] at hp'
    rw [hp', hk, add_comm, ← add_assoc, add_comm]
    exact add_nonneg hfirst hsecond

end JSR.Path
