import JSR.Join
import Mathlib.Data.Finset.Sort

/-!
# Finite marked intervals

Enumerate every marked edge wholly contained in the interval in increasing
order. Adjacent gaps are distinct, and the two gaps on either side of a
three are distinct. These conditions force a single choice of phase and
give the two possible offsets of every mark, including both end marks.
-/

open JSR.Gap Finset
open scoped Classical
noncomputable section
namespace JSR.Path

/-- Internal edges include the edge starting at the left endpoint and
exclude the edge starting at the right endpoint. -/
def internalMarks (x : Seq) (L R : ℤ) : Finset ℤ :=
  (Ico L R).filter (Mark x)

@[simp] theorem mem_internalMarks {x : Seq} {L R i : ℤ} :
    i ∈ internalMarks x L R ↔ (L ≤ i ∧ i < R) ∧ Mark x i := by
  simp only [internalMarks, mem_filter, mem_Ico]

/-- The increasing enumeration of the marked edges inside the closed
interval from L to R. Only indices in the range 0 ≤ i < k are used. -/
structure MarkedInterval (x : Seq) (L R k : ℤ) (m : ℤ → ℤ) : Prop where
  valid : ∀ a, L ≤ a → ¬ violation x a R
  long : L + 23 ≤ R
  card : k = (internalMarks x L R).card
  mem : ∀ i, 0 ≤ i → i < k → m i ∈ internalMarks x L R
  mono : ∀ i j, 0 ≤ i → i < j → j < k → m i < m j
  onto : ∀ a ∈ internalMarks x L R, ∃ i : ℤ, 0 ≤ i ∧ i < k ∧ m i = a

namespace MarkedInterval

variable {x : Seq} {L R k : ℤ} {m : ℤ → ℤ}

theorem enumerate (hl : L + 23 ≤ R) (h : ∀ a, L ≤ a → ¬ violation x a R) :
    ∃ m, MarkedInterval x L R (internalMarks x L R).card m := by
  let M := internalMarks x L R
  let f := M.orderEmbOfFin rfl
  let m (i : ℤ) := if hi : 0 ≤ i ∧ i < M.card then f ⟨i.toNat, by omega⟩ else 0
  refine ⟨m, h, hl, rfl, ?_, ?_, ?_⟩
  · intro i hi hi'
    change i < (M.card : ℤ) at hi'
    rw [show m i = _ from dite_eq_left ⟨hi, hi'⟩]
    exact M.orderEmbOfFin_mem _ _
  · intro i j hi hij hj
    change j < (M.card : ℤ) at hj
    unfold m
    rw [dite_eq_left ⟨hi, by omega⟩, dite_eq_left ⟨by omega, hj⟩]
    exact f.strictMono (Fin.mk_lt_mk.mpr (by omega))
  · intro a ha
    obtain ⟨i, rfl⟩ := (show a ∈ Set.range f by
      rw [show Set.range f = M from M.range_orderEmbOfFin rfl]
      exact ha)
    refine ⟨(i.val : ℤ), by omega, by change _ < (M.card : ℤ); omega, ?_⟩
    unfold m
    rw [dite_eq_left ⟨by omega, by omega⟩]
    exact congrArg f (Fin.ext (by simp))

variable (h : MarkedInterval x L R k m)
include h

lemma four {a : ℤ} (ha : L ≤ a) (ha' : a + 4 ≤ R) :
    ∃ t ∈ internalMarks x L R, a ≤ t ∧ t ≤ a + 3 := by
  by_contra! hn
  have nm (i : ℤ) (hi : a ≤ i) (hi' : i ≤ a + 3) : ¬ Mark x i := by
    intro hm
    exact not_lt.mpr hi' (hn i (mem_internalMarks.mpr ⟨⟨by omega, by omega⟩, hm⟩) hi)
  exact h.valid a ha (.inr (.inl ⟨ha', nm a le_rfl (by omega),
    nm (a+1) (by omega) (by omega), nm (a+2) (by omega) (by omega),
    nm (a+3) (by omega) (by omega)⟩))

lemma ends : 0 < k ∧ L ≤ m 0 ∧ m 0 ≤ L+3 ∧ R-4 ≤ m (k-1) ∧ m (k-1) < R := by
  have hl := h.long
  obtain ⟨a, ha, _, ha'⟩ := h.four (a := L) le_rfl (by omega)
  obtain ⟨b, hb, hb', _⟩ := h.four (a := R-4) (by omega) (by omega)
  obtain ⟨i, hi, hi', rfl⟩ := h.onto a ha
  obtain ⟨j, hj, hj', rfl⟩ := h.onto b hb
  have h₀ := (mem_internalMarks.mp (h.mem 0 le_rfl (by omega))).1
  have h₁ := (mem_internalMarks.mp (h.mem (k-1) (by omega) (by omega))).1
  refine ⟨by omega, h₀.1, ?_, ?_, h₁.2⟩
  · by_cases hz : i = 0
    · rwa [hz] at ha'
    exact (h.mono 0 i le_rfl (by omega) hi').le.trans ha'
  · by_cases hz : j = k-1
    · rwa [hz] at hb'
    exact hb'.trans (h.mono j (k-1) hj (by omega) (by omega)).le

lemma gap {i : ℤ} (hi : 0 ≤ i) (hi' : i+1 < k) :
    GapAt x (m i) (m (i+1) - m i) := by
  have h₀ := mem_internalMarks.mp (h.mem i hi (by omega))
  have h₁ := mem_internalMarks.mp (h.mem (i+1) (by omega) hi')
  refine ⟨sub_pos.mpr (h.mono _ _ hi (by omega) hi'), h₀.2, by rw [add_sub_cancel]; exact h₁.2, ?_⟩
  intro a ha ha' hm
  obtain ⟨j, hj, hj', he⟩ := h.onto (m i + a)
    (mem_internalMarks.mpr ⟨⟨by omega, by omega⟩, hm⟩)
  by_cases hj₀ : j < i
  · have := h.mono j i hj hj₀ (by omega)
    omega
  by_cases hj₁ : i+1 < j
  · have := h.mono (i+1) j (by omega) hj₁ hj'
    omega
  rcases show j = i ∨ j = i+1 by omega with rfl|rfl <;> omega

lemma size {i : ℤ} (hi : 0 ≤ i) (hi' : i+1 < k) :
    2 ≤ m (i+1) - m i ∧ m (i+1) - m i ≤ 4 := by
  have hg := h.gap hi hi'
  have hpos := hg.1
  have h₀ := (mem_internalMarks.mp (h.mem i hi (by omega))).1
  have h₁ := mem_internalMarks.mp (h.mem (i+1) (by omega) hi')
  constructor
  · by_contra! hd
    have he : m (i+1) = m i + 1 := by omega
    apply h.valid (m i) h₀.1
    exact .inl ⟨by omega, hg.2.1, he ▸ h₁.2⟩
  · by_contra! hd
    obtain ⟨t, ht, ht₁, ht₂⟩ := h.four (a := m i + 1) (by omega) (by omega)
    apply hg.2.2.2 (t - m i) (by omega) (by omega)
    rw [add_sub_cancel]
    exact (mem_internalMarks.mp ht).2

lemma five : 5 ≤ k := by
  have span (i : ℕ) (hi : (i : ℤ) < k) : m i ≤ m 0 + 4 * i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ] at hi ⊢
      have := ih (by omega)
      have := (h.size (i := i) (by omega) hi).2
      omega
  have hl := h.long
  have he := h.ends
  have hs := span (k-1).toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega)] at hs
  omega

private def reads (m : ℤ → ℤ) (i : ℤ) : List ℤ → Prop
  | [] => True
  | d :: w => m (i+1) - m i = d ∧ reads m (i+1) w

private lemma read_exact {i : ℤ} {w : List ℤ} (hi : 0 ≤ i)
    (hi' : i + w.length < k) (hr : reads m i w) :
    Occurs x w (m i) ∧ m i + w.sum = m (i + w.length) := by
  induction w generalizing i with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, add_zero] at hi'
    exact ⟨(mem_internalMarks.mp (h.mem i hi hi')).2, by simp⟩
  | cons a w ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hi' ⊢
    have hd := h.gap hi (by omega)
    rw [reads] at hr
    rw [hr.1] at hd
    obtain ⟨hw, he⟩ := ih (i := i+1) (by omega) (by omega) hr.2
    have ha : m i + a = m (i+1) := by omega
    rw [Occurs, ha, List.sum_cons, ← add_assoc, ha, he, add_right_comm i 1]
    exact ⟨⟨hd,hw⟩,congrArg m (add_assoc ..)⟩

private lemma avoid {i : ℤ} (w : List ℤ) (hw : w ∈ forbidden) (hi : 0 ≤ i)
    (hi' : i + w.length < k) : ¬ reads m i w := by
  intro hr
  have h₀ := (mem_internalMarks.mp (h.mem i hi (by omega))).1
  have h₁ := (mem_internalMarks.mp (h.mem (i+w.length) (by omega) hi')).1
  obtain ⟨ho, he⟩ := h.read_exact hi hi' hr
  exact h.valid _ h₀.1 (.inr (.inr ⟨w, hw, by omega, ho⟩))

lemma distinct {i : ℤ} (hi : 0 ≤ i) (hi' : i+2 < k) :
    m (i+1) - m i ≠ m (i+2) - m (i+1) := by
  have := h.size hi (by omega)
  have h₂ := h.avoid [2,2] (by simp [forbidden]) hi (by simp; omega)
  have h₃ := h.avoid [3,3] (by simp [forbidden]) hi (by simp; omega)
  have h₄ := h.avoid [4,4] (by simp [forbidden]) hi (by simp; omega)
  simp only [reads, add_assoc, and_true] at h₂ h₃ h₄
  norm_num at h₂ h₃ h₄
  omega

lemma across {i : ℤ} (hi : 0 ≤ i) (hi' : i+3 < k)
    (h₃ : m (i+2) - m (i+1) = 3) :
    m (i+1) - m i ≠ m (i+3) - m (i+2) := by
  have := h.size hi (by omega)
  have := h.distinct hi (by omega)
  have h₂ := h.avoid [2,3,2] (by simp [forbidden]) hi (by simp; omega)
  have h₄ := h.avoid [4,3,4] (by simp [forbidden]) hi (by simp; omega)
  simp only [reads, add_assoc, and_true] at h₂ h₄
  norm_num at h₂ h₄
  omega

/-- The first non-three gap fixes the bit at the first mark. If it is a
two the bit is one, and if it is a four the bit is zero. -/
def phase (m : ℤ → ℤ) : ℤ :=
  m 0 - 1 - if m 1 - m 0 = 2 ∨ (m 1 - m 0 = 3 ∧ m 2 - m 1 = 2) then 1 else 0

/-- Offset in the block relative to its second position. -/
def offset (m : ℤ → ℤ) (i : ℤ) := m i - phase m - 3 * i - 1

private lemma initial :
    (0 ≤ offset m 0 ∧ offset m 0 ≤ 1) ∧
    (0 ≤ offset m 1 ∧ offset m 1 ≤ 1) ∧
    (0 ≤ offset m 2 ∧ offset m 2 ≤ 1) := by
  have := h.five
  have h₀ := h.size (i := 0) le_rfl (by omega)
  have h₁ := h.size (i := 1) (by omega) (by omega)
  have hd := h.distinct (i := 0) le_rfl (by omega)
  norm_num at h₀ h₁ hd
  unfold offset phase
  split <;> omega

private lemma propagate {i : ℤ} (hi : 0 ≤ i) (hi' : i+3 < k)
    (h₀ : 0 ≤ offset m i ∧ offset m i ≤ 1)
    (h₁ : 0 ≤ offset m (i+1) ∧ offset m (i+1) ≤ 1)
    (h₂ : 0 ≤ offset m (i+2) ∧ offset m (i+2) ≤ 1) :
    0 ≤ offset m (i+3) ∧ offset m (i+3) ≤ 1 := by
  have hd := h.distinct (i := i+1) (by omega) (by omega)
  have he := h.distinct hi (by omega)
  have ha := h.across hi hi'
  have hs := h.size (i := i+2) (by omega) (by omega)
  rw [show i+1+1 = i+2 by omega, show i+1+2 = i+3 by omega] at hd
  rw [show i+2+1 = i+3 by omega] at hs
  unfold offset at *
  omega

lemma offset_mem {i : ℤ} (hi : 0 ≤ i) (hi' : i < k) :
    offset m i = 0 ∨ offset m i = 1 := by
  have aux (n : ℕ) (hn : (n : ℤ) < k) :
      0 ≤ offset m n ∧ offset m n ≤ 1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega with rfl|rfl|rfl|hn'
      · simpa using h.initial.1
      · simpa using h.initial.2.1
      · simpa using h.initial.2.2
      have h₀ := ih (n-3) (by omega) (by omega)
      have h₁ := ih (n-2) (by omega) (by omega)
      have h₂ := ih (n-1) (by omega) (by omega)
      rw [show ((n-2 : ℕ) : ℤ) = ((n-3 : ℕ) : ℤ)+1 by omega] at h₁
      rw [show ((n-1 : ℕ) : ℤ) = ((n-3 : ℕ) : ℤ)+2 by omega] at h₂
      rw [show (n : ℤ) = ((n-3 : ℕ) : ℤ)+3 by omega]
      exact h.propagate (by omega) (by omega) h₀ h₁ h₂
  have he := aux i.toNat (by omega)
  rw [Int.toNat_of_nonneg hi] at he
  omega

omit h in
lemma gap_bits (m : ℤ → ℤ) (i : ℤ) :
    m (i+1) - m i = 3 + offset m (i+1) - offset m i := by
  unfold offset
  ring

/-- The free letter in the block corresponding to the i-th mark. -/
def freeLetter (m : ℤ → ℤ) (s : Bool) (i : ℤ) : Bool :=
  if offset m i = 1 then s else !s

omit h in
lemma freeLetter_eq (m : ℤ → ℤ) (s : Bool) (i : ℤ) :
    freeLetter m s i = s ↔ offset m i = 1 := by
  simp [freeLetter]

lemma clean (s : Bool) : Clean (freeLetter m s) 0 k := by
  constructor
  · intro i hi hi' ht
    have h₀ := h.offset_mem hi (by omega)
    have h₁ := h.offset_mem (i := i+1) (by omega) (by omega)
    have h₂ := h.offset_mem (i := i+2) (by omega) hi'
    have hd := h.distinct hi hi'
    have h01 := gap_bits m i
    have h12 := gap_bits m (i+1)
    rw [show i+1+1 = i+2 by omega] at h12
    rw [Triple, show i+1+1 = i+2 by omega] at ht
    have he (a b : ℤ) (hab : freeLetter m s a = freeLetter m s b) :
        offset m a = 1 ↔ offset m b = 1 := by
      rw [← freeLetter_eq m s, ← freeLetter_eq m s, hab]
    have ha := he _ _ ht.1
    have hb := he _ _ ht.2
    omega
  · intro i hi hi' ha
    have flip (j : ℤ) (hj : 0 ≤ j) (hj' : j + 1 < k)
        (hj'' : ¬ Mark (freeLetter m s) j) :
        offset m (j+1) = 1 - offset m j := by
      have h₀ := h.offset_mem hj (by omega)
      have h₁ := h.offset_mem (i := j+1) (by omega) hj'
      have hd : offset m j ≠ offset m (j+1) := by
        intro he
        exact hj'' (by simp only [Mark, freeLetter, he])
      omega
    have h₀ := h.offset_mem hi (by omega)
    have h₁ := flip i hi (by omega) ha.1
    have h₂ := flip (i+1) (by omega) (by omega) ha.2.1
    have h₃ := flip (i+2) (by omega) (by omega) ha.2.2.1
    have h₄ := flip (i+3) (by omega) (by omega) ha.2.2.2
    have h24 := h.avoid [2,4,2,4] (by simp [forbidden]) hi (by simp; omega)
    have h42 := h.avoid [4,2,4,2] (by simp [forbidden]) hi (by simp; omega)
    simp only [reads, and_true] at h24 h42
    norm_num [add_assoc] at h₂ h₃ h₄ h24 h42
    unfold offset at h₀ h₁ h₂ h₃ h₄
    omega

end MarkedInterval
end JSR.Path

