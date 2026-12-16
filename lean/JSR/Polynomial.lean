import JSR.Cycles
import JSR.Locality
import JSR.Tail
import JSR.Induction

/-! # Extending the Taylor polynomial inequality from short cycles -/

noncomputable section

open Function Finset
open scoped Classical

namespace JSR.Path

open JSR.Gap

private theorem occurs_nonneg {x : Seq} {i : ℤ} {w : List ℤ}
    (h : Occurs x w i) : 0 ≤ w.sum := by
  induction w generalizing i with
  | nil => simp
  | cons b w ih =>
    rw [Occurs] at h
    exact add_nonneg h.1.1.le (ih h.2)

private theorem occurs_agree {x y : Seq} {i : ℤ} {w : List ℤ} (h : Occurs x w i)
    (he : ∀ a, i ≤ a → a ≤ i + w.sum → (Mark x a ↔ Mark y a)) :
    Occurs y w i := by
  induction w generalizing i with
  | nil => exact (he i le_rfl (by simp)).mp h
  | cons d w ih =>
    rw [Occurs] at h ⊢
    obtain ⟨⟨hd,h₀,h₁,h₂⟩, hw⟩ := h
    have hsum := occurs_nonneg hw
    simp only [List.sum_cons] at he
    refine ⟨⟨hd, (he i le_rfl (by omega)).mp h₀, (he (i+d) (by omega) (by omega)).mp h₁,
      fun a ha ha' hm => h₂ a ha ha' ((he _ (by omega) (by omega)).mpr hm)⟩, ?_⟩
    exact ih hw (fun a ha ha' => he _ (by omega) (by omega))

private theorem bad_agree {x y : Seq} {i : ℤ} (h : Bad x i)
    (he : ∀ a, i-14 ≤ a → a ≤ i → x a = y a) : Bad y i := by
  have hm (a) (ha : i-14 ≤ a) (ha' : a < i) : Mark x a ↔ Mark y a := by
    rw [Mark, Mark, he _ ha ha'.le, he _ (by omega) (by omega)]
  obtain ⟨a, ha, hv⟩ := h
  refine ⟨a, ha, ?_⟩
  rcases hv with ⟨hb, h₀, h₁⟩ | ⟨hb, h₀, h₁, h₂, h₃⟩ | ⟨w, hw, hb, ho⟩
  · exact .inl ⟨hb, (hm a ha (by omega)).mp h₀, (hm (a+1) (by omega) (by omega)).mp h₁⟩
  · exact .inr (.inl ⟨hb, mt (hm a ha (by omega)).mpr h₀,
      mt (hm _ (by omega) (by omega)).mpr h₁, mt (hm _ (by omega) (by omega)).mpr h₂,
      mt (hm _ (by omega) (by omega)).mpr h₃⟩)
  · exact .inr (.inr ⟨w, hw, hb, occurs_agree ho (fun k hk hk' => hm k (by omega) (by omega))⟩)

theorem cost_local (x : Seq) (i : ℤ) (y : Seq) (j : ℤ)
    (h : ∀ a : ℕ, a ≤ 14 → x (i - a) = y (j - a)) : cost x i = cost y j := by
  have he : ∀ a : ℤ, 0-14 ≤ a → a ≤ 0 → shift x i a = shift y j a := by
    intro a ha hb
    have h' := h (-a).toNat (by omega)
    rwa [shift, shift, show i + a = i - ↑(-a).toNat by omega,
      show j + a = j - ↑(-a).toNat by omega]
  have hb : Bad x i ↔ Bad y j := by
    have e : Bad (shift x i) 0 ↔ Bad (shift y j) 0 :=
      ⟨fun hx => bad_agree hx he, fun hy => bad_agree hy (fun a ha hb => (he a ha hb).symm)⟩
    simpa only [bad_shift, add_zero] using e
  simp only [cost, hb]

theorem sum_poly (t : ℝ) (x : Seq) (p : ℕ) :
    ∑ i ∈ range p, poly t x i = ∑ k ∈ Icc 1 7, t ^ k * (S x p k : ℝ) := by
  unfold poly
  rw [sum_comm]
  simp only [S, block, Rat.cast_sum, mul_sum]

/-- Extend a coefficient classification to arbitrary periods using local cycle sums. -/
theorem poly_estimate_of_short
    (hclass : ∀ (x : Seq) (p : ℕ), 0 < p → Periodic x (p : ℤ) →
      (Admissible x → ∀ k : ℕ, 1 ≤ k → k ≤ 7 → S x p k = 0) ∧
      ((∃ n : ℕ, 1 ≤ n ∧ n ≤ 6 ∧ (∀ k : ℕ, 1 ≤ k → k < n → S x p k = 0) ∧
        4 ≤ S x p n) ∨ ((∀ k : ℕ, 1 ≤ k → k ≤ 6 → S x p k = 0) ∧
        delta x p ≤ (S x p 7 : ℝ)))) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1 / 2^35) :
    PolyEstimate t := by
  let F (x : Seq) (i : ℤ) := poly t x i - cost x i * t^7
  have hlocal (x : Seq) (i : ℤ) (y : Seq) (j : ℤ)
      (h : ∀ a : ℕ, a ≤ 14 → x (i - a) = y (j - a)) : F x i = F y j := by
    unfold F
    rw [poly_local t x i y j h, cost_local x i y j h]
  have hsum (x : Seq) (p : ℕ) : 0 ≤ ∑ i ∈ range p, F x i ↔
      delta x p * t^7 ≤ ∑ i ∈ range p, poly t x i := by
    simp only [F, sum_sub_distrib, ← sum_mul, delta, sub_nonneg]
  have hshort (x : Seq) (p : ℕ) (hp : 0 < p) (hs : p ≤ 2 ^ 14)
      (hx : Periodic x (p : ℤ)) : 0 ≤ ∑ i ∈ range p, F x i := by
    rw [hsum, sum_poly]
    rcases (hclass x p hp hx).2 with ⟨n,hn,hn',hz,ha⟩ | ⟨hz,hb⟩
    · have hd : delta x p ≤ 2 ^ 14 := by
        rw [delta_card]
        have hc := card_le_card (filter_subset (fun i : ℕ => Bad x i) (range p))
        rw [card_range] at hc
        exact_mod_cast hc.trans hs
      refine (mul_le_mul_of_nonneg_right hd (pow_nonneg ht.le 7)).trans ?_
      refine short_poly (fun k => (S x p k : ℝ)) n hn hn'
        (fun k hk hk' => by simp [hz _ hk hk']) (by exact_mod_cast ha) ?_ ht ht'
      intro k hk hk'
      apply (S_bound x p k (by omega) hk').trans
      calc
        _ ≤ ((2 : ℝ)^14) * 11 * 5^7 := by
          have hp' : (p : ℝ) ≤ 2^14 := by exact_mod_cast hs
          gcongr
          norm_num
        _ ≤ _ := by norm_num
    · rw [sum_eq_single_of_mem 7 (by decide), mul_comm (t ^ 7)]
      · exact mul_le_mul_of_nonneg_right hb (pow_nonneg ht.le _)
      · intro k hk hk'
        rw [mem_Icc] at hk
        simp [hz k hk.1 (by omega)]
  intro x p hp hx
  refine ⟨(hsum x p).mp (cycles_nonneg F hlocal hshort x p hp hx), ?_⟩
  intro ha
  rw [sum_poly]
  apply sum_eq_zero
  intro k hk
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  simp [(hclass x p hp hx).1 ha k hl hu]

end JSR.Path
