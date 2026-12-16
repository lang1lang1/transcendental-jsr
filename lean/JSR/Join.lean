import JSR.Phase

/-! # Joining the end runs of the reduced word -/

open Function JSR.Gap
namespace JSR.Path

/-- No constant triple or alternating five-letter word in the half-open interval. -/
structure Clean (x : Seq) (l r : ℤ) : Prop where
  tri : ∀ i, l ≤ i → i+2 < r → ¬ Triple x 1 i
  alt : ∀ i, l ≤ i → i+4 < r → ¬ Alternating x i

namespace Clean

variable {x y : Seq} {l r k : ℤ}

theorem copy (h : Clean x l r) (he : ∀ i, l ≤ i → i < r → y i = x i) :
    Clean y l r := by
  constructor
  · intro i hi hj
    simp only [Triple, he i hi (by omega), he (i+1) (by omega) (by omega),
      he (i+1+1) (by omega) (by omega)]
    exact h.tri i hi hj
  · intro i hi hj
    have hm (t : ℤ) (hl : l ≤ t) (hr : t+1 < r) : Mark y t ↔ Mark x t := by
      rw [Mark, Mark, he _ hl (by omega), he _ (by omega) hr]
    rw [Alternating, hm i hi (by omega), hm (i+1) (by omega) (by omega),
      hm (i+2) (by omega) (by omega), hm (i+3) (by omega) (by omega)]
    exact h.alt i hi hj

theorem extend_left (h : Clean y l r) (he : y (l-1) = y l) (hd : y l ≠ y (l+1)) :
    Clean y (l-1) r := by
  constructor
  · intro i hi hj
    by_cases hl : l ≤ i
    · exact h.tri _ hl hj
    rw [Triple]
    grind
  · intro i hi hj
    by_cases hl : l ≤ i
    · exact h.alt _ hl hj
    rw [Alternating, Mark]
    grind

theorem extend_right (h : Clean y l r) (he : y r = y (r-1)) (hd : y (r-1) ≠ y (r-2)) :
    Clean y l (r+1) := by
  constructor
  · intro i hi hj
    by_cases hr : i+2 < r
    · exact h.tri _ hi hr
    rw [Triple]
    grind
  · intro i hi hj
    by_cases hr : i+4 < r
    · exact h.alt _ hi hr
    simp only [Alternating, Mark]
    grind

theorem insert_pair (h : Clean y l r) (he : y (r-1) = y (r-2))
    (hd : y r ≠ y (r-1)) : Clean y l (r+2) := by
  constructor
  · intro i hi hj
    by_cases hr : i+2 < r
    · exact h.tri _ hi hr
    rw [Triple]
    grind
  · intro i hi hj
    by_cases hr : i+4 < r
    · exact h.alt _ hi hr
    simp only [Alternating, Mark]
    grind

theorem periodic {q : ℕ} (h : Clean y l (l+q)) (hp : Periodic y (q : ℤ))
    (hq : 0 < q) (hl : y l = y (l+1)) (hr : y (l+q-1) = y (l+q-2))
    (hd : y (l+q-1) ≠ y l) : ∀ i, ¬ Triple y 1 i ∧ ¬ Alternating y i := by
  have h₀ : y (l+q) = y l := hp l
  have h₁ : y (l+q+1) = y (l+1) := by rw [add_right_comm, hp]
  have hall (i : ℤ) (hi : l ≤ i) (hi' : i < l+q) :
      ¬ Triple y 1 i ∧ ¬ Alternating y i := by
    constructor
    · by_cases ht : i+2 < l+q
      · exact h.tri _ hi ht
      rw [Triple]
      grind
    · by_cases ht : i+4 < l+q
      · exact h.alt _ hi ht
      simp only [Alternating, Mark]
      rcases show i = l+q-1 ∨ i = l+q-2 ∨ i = l+q-3 ∨ i = l+q-4 by omega with
        ht' | ht' | ht' | ht' <;> grind
  intro i
  let j := l + (i-l) % q
  have hj : l ≤ j := le_add_of_nonneg_right (Int.emod_nonneg _ (by omega))
  have hj' : j < l + q := add_lt_add_right (Int.emod_lt_of_pos _ (by omega)) l
  have he (a : ℤ) : y (j+a) = y (i+a) := by
    unfold j
    rw [Int.emod_def, show l + (i-l-↑q*((i-l)/↑q)) + a = i+a + (-((i-l)/↑q))*↑q by ring]
    simpa using hp.int_mul (-((i-l)/↑q)) (i+a)
  have he' : y j = y i := by simpa using he 0
  simpa only [Triple, Alternating, Mark, add_assoc, he, he'] using hall _ hj hj'

set_option maxHeartbeats 500000 in
/-- Complete each end run to length two. If they have the same sign,
append one opposite run of length two before periodic repetition. -/
theorem join (h : Clean x 0 k) (hk : 5 ≤ k) :
    ∃ (y : Seq) (q : ℕ), k ≤ q ∧ (q : ℤ) ≤ k + 4 ∧ Periodic y (q : ℤ) ∧
      (∀ i, ¬ Triple y 1 i ∧ ¬ Alternating y i) ∧
      ∀ i, 0 ≤ i → i < k → y i = x i := by
  let l : ℤ := if x 0 = x 1 then 0 else -1
  let r : ℤ := if x (k-1) = x (k-2) then k else k+1
  let b : ℤ := if x (k-1) = x 0 then r+2 else r
  have hl : l = 0 ∨ l = -1 := by unfold l; split <;> simp
  have hr : r = k ∨ r = k+1 := by unfold r; split <;> simp
  have hb : b = r ∨ b = r+2 := by unfold b; split <;> simp
  let q := (b-l).toNat
  have hq : (q : ℤ) = b-l := by unfold q; omega
  let pad : Seq := fun i => if i < 0 then x 0 else
    if i < k then x i else if i < r then x (k-1) else !x 0
  let y : Seq := fun i => pad (l + (i-l) % q)
  have hp : Periodic y (q : ℤ) := by
    intro i
    unfold y
    rw [add_sub_right_comm, Int.add_emod_right]
  have hy (i : ℤ) (hi : l ≤ i) (hi' : i < b) : y i = pad i := by
    unfold y
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    congr 1
    omega
  have he (i : ℤ) (hi : 0 ≤ i) (hi' : i < k) : y i = x i := by
    rw [hy i (by omega) (by omega)]
    simp [pad, hi', not_lt.mpr hi]
  have hl' : y l = x 0 ∧ y (l+1) = x 0 := by
    rw [hy _ le_rfl (by omega), hy _ (by omega) (by omega)]
    unfold pad l
    split_ifs <;> grind
  have hr' : y (r-1) = x (k-1) ∧ y (r-2) = x (k-1) := by
    rw [hy _ (by omega) (by omega), hy _ (by omega) (by omega)]
    unfold pad r
    split_ifs <;> grind
  have h₀ := h.copy he
  have h₁ : Clean y l k := by
    by_cases hc : x 0 = x 1
    · simpa [l, hc] using h₀
    have hle : l = 0 - 1 := by simp [l, hc]
    rw [hle]
    apply h₀.extend_left
    · rw [← hle, hl'.1, he _ (by omega) (by omega)]
    · rw [he _ (by omega) (by omega), he _ (by omega) (by omega)]
      exact hc
  have h₂ : Clean y l r := by
    by_cases hc : x (k-1) = x (k-2)
    · simpa [r, hc] using h₁
    have hre : r = k+1 := by simp [r, hc]
    rw [hre]
    apply h₁.extend_right
    · rw [show y k = x (k-1) by simpa [hre] using hr'.1, he _ (by omega) (by omega)]
    · rw [he _ (by omega) (by omega), he _ (by omega) (by omega)]
      exact hc
  have h₃ : Clean y l b ∧ y (b-1) = y (b-2) ∧ y (b-1) ≠ y l := by
    by_cases hc : x (k-1) = x 0
    · have hbe : b = r+2 := by simp [b, hc]
      have hi : y r = !x 0 := by rw [hy _ (by omega) (by omega)]; simp [pad, show ¬ r < 0 by omega, show ¬ r < k by omega]
      have hi' : y (r+1) = !x 0 := by rw [hy _ (by omega) (by omega)]; simp [pad, show ¬ r+1 < 0 by omega, show ¬ r+1 < k by omega]
      rw [hbe]
      rw [show r + 2 - 1 = r+1 by omega, show r + 2 - 2 = r by omega]
      refine ⟨h₂.insert_pair (hr'.1.trans hr'.2.symm) ?_, hi'.trans hi.symm, ?_⟩
      · rw [hi, hr'.1, hc]
        simp
      · rw [hi', hl'.1]
        simp
    · rw [show b = r by simp [b, hc]]
      exact ⟨h₂, hr'.1.trans hr'.2.symm, by rw [hr'.1, hl'.1]; exact hc⟩
  have hq' : l + (q : ℤ) = b := by omega
  refine ⟨y, q, by omega, by omega, hp, ?_, he⟩
  exact periodic (by rw [hq']; exact h₃.1) hp (by omega) (hl'.1.trans hl'.2.symm)
    (by rw [hq']; exact h₃.2.1) (by rw [hq']; exact h₃.2.2)

end Clean
end JSR.Path
