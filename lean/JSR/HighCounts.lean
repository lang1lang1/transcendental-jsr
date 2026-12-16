import JSR.Transfers

/-! # The sixth and seventh gap identities -/

namespace JSR.Gap

open Function

variable {x : Seq} {p : ℕ}

lemma indicator_nonneg (x : Seq) (w : List ℤ) (i : ℤ) : 0 ≤ indicator x w i := by
  rcases indicator_mem x w i with h | h <;> simp [h]

lemma allowed_gaps (hp : 0 < p) (hx : Periodic (pair x 1) (p : ℤ))
    (h1 : S x p 1 = 0) (h2 : S x p 2 = 0) (h3 : S x p 3 = 0)
    (h4 : S x p 4 = 0) (h5 : S x p 5 = 0) {i : ℤ} (hi : Mark x i) :
    allowed (step x i) (step x (nextMark x i)) (step x (nextMark x (nextMark x i))) := by
  have h22 := quartic_zero hp hx h1 h2 h3 h4 hi
  have h33 := (cubic_zero hp hx h1 h2 h3 hi).1
  let f := fun a => indicator x [4, 3, 4] a + indicator x [3, 4, 4] a +
    indicator x [4, 4, 3] a + 2 * indicator x [4, 4, 4] a
  have hf : Periodic f (p : ℤ) := by
    intro a
    simp only [f, periodic_indicator hx _ a]
  have hn (a : ℤ) : 0 ≤ f a := by
    unfold f
    exact add_nonneg (add_nonneg (add_nonneg (indicator_nonneg ..) (indicator_nonneg ..))
      (indicator_nonneg ..)) (mul_nonneg (by decide) (indicator_nonneg ..))
  have hz : marked x p f = 0 := by
    simp only [f, marked_add, marked_mul]
    rw [S_five hp hx h1 h2 h3 h4] at h5
    exact (mul_eq_zero.mp h5).resolve_left (by decide)
  have he := marked_zero hp hx hf hn hz hi
  have hn1 := indicator_nonneg x [4, 3, 4] i
  have hn2 := indicator_nonneg x [3, 4, 4] i
  have hn3 := indicator_nonneg x [4, 4, 3] i
  have hn4 := indicator_nonneg x [4, 4, 4] i
  unfold f at he
  refine ⟨h22.1, h33, h22.2, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a,b,c⟩
    have hl : indicator x [4,3,4] i = 1 := by simp [indicator, a, b, c]
    linarith
  · rintro ⟨a,b,c⟩
    have hl : indicator x [3,4,4] i = 1 := by simp [indicator, a, b, c]
    linarith
  · rintro ⟨a,b,c⟩
    have hl : indicator x [4,4,3] i = 1 := by simp [indicator, a, b, c]
    linarith
  · rintro ⟨a,b,c⟩
    have hl : indicator x [4,4,4] i = 1 := by simp [indicator, a, b, c]
    linarith

/-- At span eight, a triple ending in three must be `323`. -/
lemma span_three {a b c : ℤ} (ha : letterOK a) (hb : letterOK b) (hc : letterOK c)
    (h : allowed a b c) (h' : ¬ (b = 2 ∧ c = 2)) (h'' : ¬ (b = 3 ∧ c = 3)) :
    8 ≤ a + b + c ∧ (a + b + c = 8 ∧ (c = 3 ∨ a = 3) → b = 2) := by
  have h2 := h.1
  have h3 := h.2.1
  have h232 := h.2.2.1
  clear h
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> first | decide | omega

lemma span_five {a b c d e : ℤ} (ha : letterOK a) (hb : letterOK b) (hc : letterOK c)
    (hd : letterOK d) (he : letterOK e) (h : allowed a b c) (h' : allowed b c d)
    (h'' : allowed c d e) (hde : ¬ (d = 2 ∧ e = 2)) (hde' : ¬ (d = 3 ∧ e = 3)) : 14 ≤ a + b + c + d + e := by
  have hs := span_three ha hb hc h h'.1 h'.2.1
  have ht := span_three hc hd he h'' hde hde'
  have h2 := h.1
  have h232 := h'.2.2.1
  clear h h' h'' hde'
  have hab : 5 ≤ a+b := by unfold letterOK at ha hb; omega
  have hde5 : 5 ≤ d+e := by unfold letterOK at hd he; omega
  clear ha hb hd he h2 hde
  rcases hc with rfl | rfl | rfl <;> omega

lemma mark_ahead (h : Separated x) {i : ℤ} (hi : Mark x i) (r : ℤ) :
    0 < r ∧ Mark x (i + r) ↔
    r = step x i ∨ (0 < r - step x i ∧ Mark x (nextMark x i + (r - step x i))) := by
  rw [show nextMark x i + (r - step x i) = i + r by unfold nextMark; ring]
  have hg := h.gap i hi
  constructor
  · rintro ⟨hr, hm⟩
    have hn : ¬ r < step x i := fun hl => hg.2.2.2 r hr hl hm
    exact or_iff_not_imp_left.mpr (fun _ => ⟨by omega, hm⟩)
  · rintro (rfl | ⟨hr, hm⟩)
    · exact ⟨hg.1, hg.2.2.1⟩
    · exact ⟨lt_trans hg.1 (by omega), hm⟩

lemma edges_model (h : Separated x) {i : ℤ} (hi : Mark x i)
    (ha : ∀ j, Mark x j →
      allowed (step x j) (step x (nextMark x j)) (step x (nextMark x (nextMark x j)))) :
    ∀ r : ℤ, 0 < r → r ≤ 13 → edges x i r =
      modelEdge (step x i) (step x (nextMark x i)) (step x (nextMark x (nextMark x i)))
        (step x (nextMark x (nextMark x (nextMark x i)))) r := by
  intro r hr hr'
  have hb := h.next hi
  have hc := h.next hb
  have hd := h.next hc
  have he := h.next hd
  have hs := span_five (step_mem x i) (step_mem x _) (step_mem x _) (step_mem x _) (step_mem x _)
    (ha i hi) (ha _ hb) (ha _ hc) (ha _ hd).1 (ha _ hd).2.1
  let k := nextMark x (nextMark x (nextMark x (nextMark x i)))
  let t := r - step x i - step x (nextMark x i) - step x (nextMark x (nextMark x i)) -
    step x (nextMark x (nextMark x (nextMark x i)))
  have ht : ¬ (0 < t ∧ Mark x (k + t)) := by
    rintro ⟨hpos, hm⟩
    exact (h.gap k he).2.2.2 t hpos (by unfold k t; omega) hm
  have hm := mark_ahead h hi r
  rw [mark_ahead h hb, mark_ahead h hc, mark_ahead h hd, iff_false_intro ht] at hm
  simp only [or_false] at hm
  unfold edges modelEdge
  have hm' := (and_iff_right hr).symm.trans hm
  unfold Mark at hm'
  by_cases hu : x (i + r) = x (i + r + 1)
  · have heq := hm'.mp hu
    rw [ite_eq_left hu, ite_eq_left]
    omega
  · rw [ite_eq_right hu, ite_eq_right]
    intro hh
    apply hu
    apply hm'.mpr
    omega

def atTriple (x : Seq) (V : ℤ → ℤ → ℤ → ℤ) (i : ℤ) : ℚ :=
  V (step x i) (step x (nextMark x i)) (step x (nextMark x (nextMark x i)))

lemma periodic_atTriple (hx : Periodic (pair x 1) (p : ℤ)) (V : ℤ → ℤ → ℤ → ℤ) :
    Periodic (atTriple x V) (p : ℤ) := by
  have hn (i : ℤ) : nextMark x (i + p) = nextMark x i + p := by
    rw [nextMark, nextMark, periodic_step hx i, add_right_comm]
  intro i
  simp only [atTriple, hn, periodic_step hx _]

noncomputable def residualSix (x : Seq) (i : ℤ) : ℚ :=
  4 * (indicator x [2,4,2,4] i + indicator x [4,2,4,2] i) +
    (atTriple x transferSix i - atTriple x transferSix (nextMark x i))

noncomputable def residualQ (x : Seq) (i : ℤ) : ℚ :=
  8 * indicator x [4,4] i + (atTriple x transferQ i - atTriple x transferQ (nextMark x i))

lemma cast_indicator (x : Seq) (i a b c d : ℤ) :
    ((if step x i = a ∧ step x (nextMark x i) = b ∧ step x (nextMark x (nextMark x i)) = c ∧
      step x (nextMark x (nextMark x (nextMark x i))) = d then 1 else 0 : ℤ) : ℚ) =
        indicator x [a,b,c,d] i := by
  simp only [indicator, apply_ite Int.cast, Int.cast_one, Int.cast_zero]
  split_ifs <;> tauto

lemma residual_six_cast (x : Seq) (i : ℤ) :
    (localSix (step x i) (step x (nextMark x i)) (step x (nextMark x (nextMark x i)))
        (step x (nextMark x (nextMark x (nextMark x i)))) : ℚ) = residualSix x i := by
  simp only [localSix, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, cast_indicator,
    residualSix, atTriple]

lemma residual_Q_cast (x : Seq) (i : ℤ) :
    (localQ (step x i) (step x (nextMark x i)) (step x (nextMark x (nextMark x i)))
        (step x (nextMark x (nextMark x (nextMark x i)))) : ℚ) = residualQ x i := by
  simp only [localQ, residualQ, atTriple, indicator, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, apply_ite Int.cast, Int.cast_one, Int.cast_zero]
  split_ifs <;> first | rfl | tauto

lemma local_residuals (h : Separated x)
    (ha : ∀ j, Mark x j →
      allowed (step x j) (step x (nextMark x j)) (step x (nextMark x (nextMark x j))))
    (i : ℤ) (hi : Mark x i) :
    (weightSix (step x i) (edges x i) : ℚ) = 6 * residualSix x i ∧
    (weightSeven (step x i) (edges x i) : ℚ) = 7 * (residualQ x i - 4 * residualSix x i) := by
  have hm := local_high (step x i) (edges_model h hi ha)
  have hc := ha _ (h.next (h.next hi))
  have he := four_gap_algebra (step_mem x _) (step_mem x _) (step_mem x _) (step_mem x _)
    (ha i hi) (ha _ (h.next hi)) hc.1 hc.2.1
  rw [hm.1, hm.2, he.1, he.2]
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat, residual_six_cast, residual_Q_cast,
    and_self]

theorem high_counts (hp : 0 < p) (hx : Periodic (pair x 1) (p : ℤ))
    (h1 : S x p 1 = 0) (h2 : S x p 2 = 0) (h3 : S x p 3 = 0)
    (h4 : S x p 4 = 0) (h5 : S x p 5 = 0) :
    rowSix x p = 4 * (gapCount x p [2,4,2,4] + gapCount x p [4,2,4,2]) ∧
    rowSeven x p + 4 * rowSix x p = 8 * gapCount x p [4,4] := by
  have h := separated hp hx ⟨h1, h2⟩
  have ha := fun j (hj : Mark x j) => allowed_gaps hp hx h1 h2 h3 h4 h5 hj
  have h6 := rowSix_marked hx h
  have h7 := rowSeven_marked hx h
  rw [marked_congr (p := p) (fun i hi => (local_residuals h ha i hi).1)] at h6
  rw [marked_congr (p := p) (fun i hi => (local_residuals h ha i hi).2)] at h7
  simp only [residualSix, residualQ, marked_mul, marked_add, marked_sub,
    marked_next hx h (periodic_atTriple hx _)] at h6 h7
  unfold gapCount
  constructor <;> linarith only [h6, h7]

end JSR.Gap
