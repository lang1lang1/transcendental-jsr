import JSR.Windows
import JSR.HighCoeff

/-! Conditional coefficient identities and the number of bad windows. -/

open Finset Function
open scoped Classical
noncomputable section
namespace JSR.Path
open JSR.Gap

variable {x : Seq} {p : ℕ}

def HighIdentities (x : Seq) (p : ℕ) : Prop :=
  S x p 1 = 0 → S x p 2 = 0 → S x p 3 = 0 → S x p 4 = 0 → S x p 5 = 0 →
    S x p 6 = 4 * (gapCount x p [2,4,2,4] + gapCount x p [4,2,4,2]) ∧
    S x p 7 + 4 * S x p 6 = 8 * gapCount x p [4,4]

theorem periodic_occurs (hx : Periodic x (p : ℤ)) (w : List ℤ) :
    Periodic (Occurs x w) (p : ℤ) := by
  have he : shift x p = x := funext fun i => by rw [shift, add_comm]; exact hx i
  intro i
  rw [add_comm, ← occurs_shift, he]

lemma gap_nonneg (h : Separated x) (w : List ℤ) : 0 ≤ gapCount x p w := by
  rw [gapCount_spec h]
  exact count_nonneg _ _

lemma gap_vanish (hp : 0 < p) (hx : Periodic x (p : ℤ)) (h : Separated x)
    (w : List ℤ) : gapCount x p w = 0 ↔ ∀ i, ¬ Occurs x w i := by
  rw [gapCount_spec h, count_zero_iff hp (periodic_occurs hx w)]

lemma gap22_mono (h : Separated x) : gapCount x p [2,2,2] ≤ gapCount x p [2,2] := by
  rw [gapCount_spec h, gapCount_spec h, count_card, count_card]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hr, he⟩ := mem_filter.mp hi
  rw [mem_filter]
  simp only [Occurs] at he ⊢
  exact ⟨hr, he.1, he.2.1, he.2.2.1.2.1⟩

theorem good_coeff (hp : 0 < p) (hx : Periodic x (p : ℤ))
    (hh : HighIdentities x p) (ha : Admissible x) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 7) :
    S x p k = 0 := by
  obtain ⟨h₁,h₂,hw⟩ := (admissible_iff x).mp ha
  have he := periodic_edges hx
  obtain ⟨h1,h2⟩ := (S_one_two_zero_iff hp he).mpr ⟨(no_adjacent_iff x).mp h₁,h₂⟩
  have h := separated hp he ⟨h1,h2⟩
  have z (w : List ℤ) (hm : w ∈ forbidden) := (gap_vanish hp hx h w).mpr (hw w hm)
  have z44 := z [4,4] (by decide)
  have h3 : S x p 3 = 0 := by
    rw [S_three hp he h1 h2, z [2,2] (by decide), z [3,3] (by decide)]
    have hle := gap22_mono (p := p) h
    rw [z [2,2] (by decide)] at hle
    linarith only [hle, gap_nonneg (p := p) h [2,2,2]]
  have h4 : S x p 4 = 0 := by
    rw [S_four hp he h1 h2 h3, z [2,2] (by decide), z [2,3,2] (by decide)]
    norm_num
  have h5 : S x p 5 = 0 := by
    have no44 := hw [4,4] (by decide)
    have hf (a : ℤ) : gapCount x p [4,4,a] = 0 := by
      apply (gap_vanish hp hx h _).mpr
      intro i ho
      simp only [Occurs] at ho
      exact no44 i ⟨ho.1, ho.2.1, ho.2.2.1.2.1⟩
    have hl : gapCount x p [3,4,4] = 0 := by
      apply (gap_vanish hp hx h _).mpr
      intro i ho
      rw [Occurs] at ho
      exact no44 _ ho.2
    rw [S_five hp he h1 h2 h3 h4, z [4,3,4] (by decide), hl, hf, hf]
    norm_num
  obtain ⟨h6,h7⟩ := hh h1 h2 h3 h4 h5
  rw [z [2,4,2,4] (by decide), z [4,2,4,2] (by decide)] at h6
  norm_num at h6
  rw [h6, z44] at h7
  norm_num at h7
  interval_cases k <;> assumption

/-- A double four spans ten signs and is contained in six windows, counted with
multiplicity even when several window ends coincide modulo p. -/
theorem cover_double_four (hp : 0 < p) (hx : Periodic x (p : ℤ))
    (hh : HighIdentities x p) (h1 : S x p 1 = 0) (h2 : S x p 2 = 0)
    (h3 : S x p 3 = 0) (h4 : S x p 4 = 0) (h5 : S x p 5 = 0) (h6 : S x p 6 = 0) :
    delta x p ≤ 6 * (gapCount x p [4,4] : ℝ) := by
  have he := periodic_edges hx
  have h := separated hp he ⟨h1,h2⟩
  have gn := gap_nonneg (p := p) h
  have hn : ∀ w ∈ forbidden, w ≠ [4,4] → ∀ i, ¬ Occurs x w i := by
    intro w hw hn
    apply (gap_vanish hp hx h w).mp
    have a := S_three hp he h1 h2
    have b := S_four hp he h1 h2 h3
    have c := S_five hp he h1 h2 h3 h4
    have d := (hh h1 h2 h3 h4 h5).1
    simp only [h3] at a
    rw [h4] at b
    rw [h5] at c
    rw [h6] at d
    simp [forbidden] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · linarith only [b, gn [2,2], gn [2,3,2]]
    · linarith only [a, gap22_mono (p := p) h, gn [3,3]]
    · linarith only [b, gn [2,2], gn [2,3,2]]
    · linarith only [c, gn [4,3,4], gn [3,4,4], gn [4,4,3], gn [4,4,4]]
    · contradiction
    · linarith only [d, gn [2,4,2,4], gn [4,2,4,2]]
    · linarith only [d, gn [2,4,2,4], gn [4,2,4,2]]
  let hit : ℤ → ℝ := fun i => if Occurs x [4,4] i then 1 else 0
  have hitp : Periodic hit (p : ℤ) :=
    (periodic_occurs hx [4,4]).comp (fun b : Prop => if b then (1 : ℝ) else 0)
  have hits : ∑ i ∈ range p, hit i = (gapCount x p [4,4] : ℝ) := by
    rw [gapCount_spec h, count_card]
    simp [hit]
  have hc (i : ℤ) : cost x i ≤ ∑ r ∈ range 6, hit (-9-r+i) := by
    have hpos (r : ℕ) (_ : r ∈ range 6) : 0 ≤ hit (-9-r+i) := by
      unfold hit
      split <;> norm_num
    unfold cost
    split
    next hb =>
      obtain ⟨a, ha, (ht | hl | ⟨w, hw, hend, ho⟩)⟩ := hb
      · exact False.elim ((S_one_zero_iff hp he).mp h1 a ht.2)
      · exact False.elim (h.cover a hl.2)
      have : w = [4,4] := by_contra fun hne => hn w hw hne a ho
      subst w
      norm_num at hend
      let r := (i-9-a).toNat
      have hr : r ∈ range 6 := mem_range.mpr (by unfold r; omega)
      apply le_trans _ (single_le_sum hpos hr)
      rw [show -9-(r : ℤ)+i = a by unfold r; omega]
      simp [hit, ho]
    next => exact sum_nonneg hpos
  apply le_trans (sum_le_sum (fun i (_ : i ∈ range p) => hc i))
  rw [sum_comm]
  simp only [sum_shift hitp, hits, sum_const, card_range, nsmul_eq_mul]
  norm_num

private def Counted (a : ℚ) : Prop := ∃ n : ℕ, a = n

private lemma Counted.add {a b : ℚ} (ha : Counted a) (hb : Counted b) :
    Counted (a + b) := by
  obtain ⟨m,rfl⟩ := ha
  obtain ⟨n,rfl⟩ := hb
  exact ⟨m+n, by simp⟩

private lemma Counted.sub {a b : ℚ} (ha : Counted a) (hb : Counted b) (he : b ≤ a) :
    Counted (a - b) := by
  obtain ⟨m,rfl⟩ := ha
  obtain ⟨n,rfl⟩ := hb
  exact ⟨m-n, (Nat.cast_sub (by exact_mod_cast he)).symm⟩

private lemma Counted.threshold {a b : ℚ} (ha : Counted a) (he : b = 4 * a) :
    b = 0 ∨ 4 ≤ b := by
  obtain ⟨n,rfl⟩ := ha
  rw [he]
  cases n with
  | zero => simp
  | succ n => right; push_cast; linarith [(Nat.cast_nonneg (α := ℚ) n)]

private lemma counted (p : ℕ) (P : ℤ → Prop) : Counted (count p P) :=
  ⟨_, count_card p P⟩

theorem classify_period (hp : 0 < p) (hx : Periodic x (p : ℤ)) (hh : HighIdentities x p) :
    (Admissible x → ∀ k : ℕ, 1 ≤ k → k ≤ 7 → S x p k = 0) ∧
    ((∃ n : ℕ, 1 ≤ n ∧ n ≤ 6 ∧ (∀ k : ℕ, 1 ≤ k → k < n → S x p k = 0) ∧
      4 ≤ S x p n) ∨ ((∀ k : ℕ, 1 ≤ k → k ≤ 6 → S x p k = 0) ∧
      delta x p ≤ (S x p 7 : ℝ))) := by
  refine ⟨good_coeff hp hx hh, ?_⟩
  have he := periodic_edges hx
  obtain h1 | h1 := (counted _ _).threshold (S_one_count he)
  case inr => exact .inl ⟨1, le_rfl, by decide, fun k hk hk' => by omega, h1⟩
  obtain h2 | h2 := (counted _ _).threshold (S_two_alternating hp he h1)
  case inr => exact .inl ⟨2, by decide, by decide, fun k hk hk' => by interval_cases k; assumption, h2⟩
  have h := separated hp he ⟨h1,h2⟩
  have g (w : List ℤ) : Counted (gapCount x p w) := by
    rw [gapCount_spec h]
    exact counted _ _
  obtain h3 | h3 := (((g _).sub (g _) (gap22_mono h)).add (g _)).threshold
    (S_three hp he h1 h2)
  case inr =>
    exact .inl ⟨3, by decide, by decide, fun k hk hk' => by interval_cases k <;> assumption, h3⟩
  obtain h4 | h4 := (((g [2,2]).add (g [2,2])).add (g [2,3,2])).threshold
    (show S x p 4 = _ by rw [S_four hp he h1 h2 h3]; ring)
  case inr =>
    exact .inl ⟨4, by decide, by decide, fun k hk hk' => by interval_cases k <;> assumption, h4⟩
  have g444 := (g [4,4,4]).add (g [4,4,4])
  rw [← two_mul] at g444
  obtain h5 | h5 := ((((g _).add (g _)).add (g _)).add g444).threshold
    (S_five hp he h1 h2 h3 h4)
  case inr =>
    exact .inl ⟨5, by decide, by decide, fun k hk hk' => by interval_cases k <;> assumption, h5⟩
  obtain ⟨h₆,h₇⟩ := hh h1 h2 h3 h4 h5
  obtain h6 | h6 := ((g _).add (g _)).threshold h₆
  case inr =>
    exact .inl ⟨6, by decide, by decide, fun k hk hk' => by interval_cases k <;> assumption, h6⟩
  right
  refine ⟨fun k hk hk' => by interval_cases k <;> assumption, ?_⟩
  apply (cover_double_four hp hx hh h1 h2 h3 h4 h5 h6).trans
  exact_mod_cast (show 6 * gapCount x p [4,4] ≤ S x p 7 by
    linarith only [h₇,h6,gap_nonneg (p := p) h [4,4]])

end JSR.Path
