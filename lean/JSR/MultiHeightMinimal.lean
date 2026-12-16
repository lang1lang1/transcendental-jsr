import JSR.MultiDefs

/-! # Minimal integral dependences among exponential rates -/

noncomputable section
open Finset Function
open scoped Classical

namespace JSR.Multi

variable {I : Type} [Fintype I] {l : I → ℝ}

def support (z : I → ℤ) := univ.filter (fun i => z i ≠ 0)

@[simp] lemma mem_support {z : I → ℤ} {i : I} : i ∈ support z ↔ z i ≠ 0 := by
  simp [support]

lemma restrict_weight (l : I → ℝ) (z : I → ℤ) :
    weight (fun i : support z => l i) (fun i => z i) = weight l z := by
  rw [weight, weight, sum_coe_sort (f := fun i => l i * (z i : ℝ))]
  exact sum_subset (subset_univ _) fun i _ hi => by
    simp only [mem_support, not_not] at hi
    simp [hi]

theorem minimal_dependence (hl : ∀ i, 0 < l i) {z : I → ℤ}
    (h : weight l z = 0) (hne : ∃ i, z i ≠ 0) :
    ∃ s : Finset I, s.Nonempty ∧ ∃ r : s → ℤ, Minimal (fun i : s => l i) r := by
  let P := fun n : ℕ => ∃ v : I → ℤ, weight l v = 0 ∧ (∃ i, v i ≠ 0) ∧ (support v).card = n
  have hex : ∃ n, P n := ⟨_, z, h, hne, rfl⟩
  obtain ⟨v,hv,⟨i,hi⟩,hc⟩ := Nat.find_spec hex
  let s := support v
  let l' : s → ℝ := fun j => l j
  let r : s → ℤ := fun j => v j
  have hr : weight l' r = 0 := (restrict_weight l v).trans hv
  have hmin (u : s → ℤ) (hu : weight l' u = 0) (a : s) (ha : u a = 0) (b : s) : u b = 0 := by
    by_contra hb
    let w : I → ℤ := fun j => if hj : j ∈ s then u ⟨j,hj⟩ else 0
    have hw (j : s) : w j = u j := by simp [w]
    have he : weight l w = 0 := by
      rw [weight, ← sum_subset (subset_univ s) (by
        intro j _ hj
        simp [w, hj]), ← sum_coe_sort]
      simpa only [hw, l', weight] using hu
    have hsub : support w ⊆ s.erase a.val := by
      intro j hj
      rw [mem_support] at hj
      refine mem_erase.mpr ⟨?_, ?_⟩
      · intro hja
        rw [hja, hw, ha] at hj
        exact hj rfl
      · by_contra hjs
        simp [w, hjs] at hj
    have hlt := (card_le_card hsub).trans_lt (card_erase_lt_of_mem a.property)
    have hlo := Nat.find_min' hex (show P (support w).card from
      ⟨w, he, ⟨b, (hw b).symm ▸ hb⟩, rfl⟩)
    exact (not_lt_of_ge hlo) (hlt.trans_eq hc)
  refine ⟨s, ⟨i, mem_support.mpr hi⟩, r, fun j => hl j, fun j => (mem_support (z := v) (i := j.val)).mp j.property,
    hr, ?_⟩
  intro u hu a b
  let w : s → ℤ := fun k => u k * r b - u b * r k
  have hw : weight l' w = 0 := by
    have he : weight l' w = weight l' u * r b - u b * weight l' r := by
      rw [weight, weight, weight, sum_mul, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      unfold w
      push_cast
      ring
    rw [he, hu, hr]
    ring
  exact sub_eq_zero.mp (hmin w hw b (by simp [w]) a)

def Incommensurable (l : I → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ a b : ℤ, a ≠ 0 → b ≠ 0 →
    l i * a + l j * b ≠ 0

theorem same_sign [Nonempty I] (hl : Incommensurable l) {r : I → ℤ} (hr : Minimal l r) :
    ∃ i j, i ≠ j ∧ 0 < r i * r j := by
  let i := Classical.arbitrary I
  have hz := hr.2.2.1
  rw [weight] at hz
  have he : ∃ j, j ≠ i := by
    by_contra! h
    rw [sum_eq_single i] at hz
    · exact (mul_ne_zero (hr.1 i).ne' (Int.cast_ne_zero.mpr (hr.2.1 i))) hz
    · exact fun j _ hji => (hji (h j)).elim
    · simp
  obtain ⟨j,hji⟩ := he
  by_contra! hn
  have hh : (univ : Finset I) = {i,j} := by
    ext k
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    by_contra! hk
    have h₁ := hn i j (Ne.symm hji)
    have h₂ := hn k i hk.1
    have h₃ := hn k j hk.2
    have hp := mul_nonneg_of_nonpos_of_nonpos h₂ h₃
    have hnij := lt_of_le_of_ne h₁ (mul_ne_zero (hr.2.1 i) (hr.2.1 j))
    have hk2 := sq_pos_of_ne_zero (hr.2.1 k)
    nlinarith [mul_neg_of_pos_of_neg hk2 hnij]
  rw [hh, sum_pair (Ne.symm hji)] at hz
  exact hl i j (Ne.symm hji) _ _ (hr.2.1 i) (hr.2.1 j) hz

end JSR.Multi
