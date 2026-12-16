import JSR.HighCounts

/-!
# Reflection and the long supports in the insertion calculation

The four-letter words `3242, 4242, 3244, 4244` have span at least eleven.
At these spans only intervals of lengths twelve and fourteen and the
twelve-edge interval with an interior pair removed survive.
-/

namespace JSR.Gap

open Finset

def reflect (m : ℤ) (A : Finset ℤ) : Finset ℤ := A.image (fun a => m - a)

@[simp] lemma mem_reflect {m a : ℤ} {A : Finset ℤ} : a ∈ reflect m A ↔ m - a ∈ A := by
  rw [reflect, mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rwa [sub_sub_cancel]
  · intro ha
    exact ⟨_, ha, sub_sub_cancel ..⟩

@[simp] lemma card_reflect (m : ℤ) (A : Finset ℤ) : (reflect m A).card = A.card :=
  card_image_of_injective _ (fun _ _ h => by omega)

lemma phase_reflect (A w : Finset ℤ) (m s a : ℤ) :
    phase (reflect m A) (reflect s w) (m - (a + s)) = phase A w a := by
  have he : ((reflect s w).filter (fun r => m - (a + s) + r ∈ reflect m A)) =
      reflect s (w.filter (fun r => a + r ∈ A)) := by
    ext r
    simp only [mem_reflect, mem_filter]
    rw [show m - (m - (a + s) + r) = a + (s - r) by ring]
  rw [phase, he, card_reflect, phase]

theorem H_reflect (A w : Finset ℤ) (m s : ℤ) :
    H (reflect m A) s (reflect s w) = H A s w := by
  rw [H, H, card_reflect]
  congr 1
  symm
  apply sum_bij (fun a _ => m - (a + s))
  · intro a ha
    simp only [mem_filter, mem_reflect, sub_sub_cancel] at ha ⊢
    rw [show m - (m - (a + s) + s) = a by ring]
    exact ha.symm
  · intro a _ b _ h
    omega
  · intro a ha
    simp only [mem_filter, mem_reflect] at ha
    refine ⟨m - (a + s), ?_, by ring⟩
    rw [mem_filter, show m - (a + s) + s = m - a by ring]
    exact ha.symm
  · intro a _
    exact (phase_reflect A w m s a).symm

def hole (r : ℤ) : Finset ℤ := Ico 0 12 \ Ico (2 * r) (2 * r + 2)

lemma reflect_interval (b : ℤ) : reflect (b - 1) (Ico 0 b) = Ico 0 b := by
  ext a
  simp only [mem_reflect, mem_Ico]
  omega

lemma reflect_hole (r : ℤ) : reflect 11 (hole r) = hole (5 - r) := by
  ext a
  simp only [hole, mem_reflect, mem_sdiff, mem_Ico]
  omega

lemma H_interval_reverse (b s : ℤ) (w : Finset ℤ) :
    H (Ico 0 b) s (reflect s w) = H (Ico 0 b) s w := by
  simpa only [reflect_interval] using H_reflect (Ico 0 b) w (b - 1) s

lemma H_hole_reverse (r s : ℤ) (w : Finset ℤ) :
    H (hole (5 - r)) s (reflect s w) = H (hole r) s w := by
  simpa only [reflect_hole] using H_reflect (hole r) w 11 s

noncomputable def longSix (s : ℤ) (w : Finset ℤ) : ℚ :=
  H (Ico 0 12) s w + H (Ico 0 14) s w

noncomputable def longQ (s : ℤ) (w : Finset ℤ) : ℚ :=
  H (Ico 0 14) s w + 4 * H (Ico 0 12) s w +
    2 * (H (hole 1) s w + H (hole 2) s w + H (hole 3) s w + H (hole 4) s w)

theorem long_reverse (s : ℤ) (w : Finset ℤ) :
    longSix s (reflect s w) = longSix s w ∧ longQ s (reflect s w) = longQ s w := by
  have h (r : ℤ) : H (hole r) s (reflect s w) = H (hole (5 - r)) s w := by
    simpa only [sub_sub_cancel] using H_hole_reverse (5 - r) s w
  simp only [longSix, longQ, H_interval_reverse, h]
  norm_num
  ring

theorem holes_3242 :
    H (hole 1) 11 {3,5,9} = 4 ∧ H (hole 2) 11 {3,5,9} = 4 ∧
    H (hole 3) 11 {3,5,9} = -4 ∧ H (hole 4) 11 {3,5,9} = 4 := by decide +kernel

theorem long_values :
    (longSix 11 {3,5,9} = -16 ∧ longQ 11 {3,5,9} = -12) ∧
    (longSix 12 {4,6,10} = -8 ∧ longQ 12 {4,6,10} = -8) ∧
    (longSix 13 {3,5,9} = -4 ∧ longQ 13 {3,5,9} = -4) ∧
    (longSix 14 {4,6,10} = 0 ∧ longQ 14 {4,6,10} = 0) := by decide +kernel

/-- Each side of the insertion sees a neighbor in `{3,4}`. -/
theorem neighbor_left (a : ℤ) (ha : a = 3 ∨ a = 4) :
    longSix (a + 10) {a, a + 2, a + 6} - longSix (a + 8) {a, a + 2, a + 6} =
      (if a = 4 then 8 else 12) ∧
    longQ (a + 10) {a, a + 2, a + 6} - longQ (a + 8) {a, a + 2, a + 6} = 8 := by
  rcases ha with rfl | rfl <;> decide +kernel

theorem neighbor_right (b : ℤ) (hb : b = 3 ∨ b = 4) :
    longSix (b + 10) {4,8,10} - longSix (b + 8) {2,6,8} =
      (if b = 4 then 8 else 12) ∧
    longQ (b + 10) {4,8,10} - longQ (b + 8) {2,6,8} = 8 := by
  have h1 := long_reverse (b + 10) {b, b + 2, b + 6}
  have h2 := long_reverse (b + 8) {b, b + 2, b + 6}
  have hr1 : reflect (b + 10) {b, b + 2, b + 6} = {4,8,10} := by
    ext a
    simp only [mem_reflect, mem_insert, mem_singleton]
    omega
  have hr2 : reflect (b + 8) {b, b + 2, b + 6} = {2,6,8} := by
    ext a
    simp only [mem_reflect, mem_insert, mem_singleton]
    omega
  rw [hr1] at h1
  rw [hr2] at h2
  rw [h1.1, h1.2, h2.1, h2.2]
  exact neighbor_left b hb

/-- Contribution of a sampled correlation to the coefficient of the gap word. -/
noncomputable def HC (j : ℕ) (A : List ℤ) (s : ℤ) (w : Finset ℤ) : ℚ :=
  H (offsets j A).toFinset s w

theorem corr_gap_sum {x : Seq} {p : ℕ} (hx : Function.Periodic (pair x 1) (p : ℤ))
    (j : ℕ) (A : List ℤ) (hf : fits (offsets j A)) :
    corr x p j A =
      (-1 : ℚ) ^ (offsets j A).length *
        (p - 2 * (offsets j A).length * count p (Mark x)) +
      ∑ s ∈ Ioc 0 (13 : ℤ), ∑ w ∈ (Ioo 0 s).powerset, HC j A s w * N x p s w := by
  have hnd : (offsets j A).Nodup := hf.imp (fun h => (sub_pos.mp h.1).ne)
  have he (i : ℤ) : edgeProd x (offsets j A) i =
      ∏ a ∈ (offsets j A).toFinset, pair x 1 (i + a) := by
    rw [edgeProd, List.prod_toFinset _ hnd]
  have hd : ∀ a ∈ (offsets j A).toFinset, ∀ b ∈ (offsets j A).toFinset, b - a ≤ 13 := by
    intro a ha b hb
    rw [List.mem_toFinset] at ha hb
    obtain ⟨u, rfl⟩ := List.mem_iff_get.mp ha
    obtain ⟨v, rfl⟩ := List.mem_iff_get.mp hb
    rcases lt_trichotomy u v with h | h | h
    · exact (hf.rel_get_of_lt h).2
    · rw [h]; simp
    · have := (hf.rel_get_of_lt h).1
      omega
  rw [corr, sample_eq, funext he, gap_sum hx _ 13 hd, List.toFinset_card_of_nodup hnd]
  rfl

lemma HC_short (j : ℕ) (A : List ℤ) (hA : (offsets j A).all
    (fun a => decide (0 ≤ a ∧ a ≤ 10)) = true) (s : ℤ) (hs : 11 ≤ s) (w : Finset ℤ) :
    HC j A s w = 0 := by
  apply H_zero
  intro a ha hb
  have hm := List.all_eq_true.mp hA
  have h1 := of_decide_eq_true (hm _ (List.mem_toFinset.mp ha))
  have h2 := of_decide_eq_true (hm _ (List.mem_toFinset.mp hb))
  omega

noncomputable def JG6 (j : ℕ) (s : ℤ) (w : Finset ℤ) : ℚ :=
  let c := fun A => HC j A s w
  c [0,1,2,3,4,5] + 10 * c [0,1,2,3] + 2 * c [0,2,3,4] + 2 * c [0,1,3,4] +
    85 / 3 * c [0,1] + 2 * c [0,1,2,4] + 16 * c [0,2] + 6 * c [0,3]

noncomputable def JG7 (j : ℕ) (s : ℤ) (w : Finset ℤ) : ℚ :=
  let c := fun A => HC j A s w
  687 / 7 * c [0] + c [0,1,2,3,4,5,6] + 13 * c [0,1,2,3,4] + 2 * c [0,2,3,4,5] +
    2 * c [0,1,3,4,5] + 57 * c [0,1,2] + 2 * c [0,1,2,4,5] + 26 * c [0,2,3] +
    6 * c [0,3,4] + 2 * c [0,1,2,3,5] + 26 * c [0,1,3] + 4 * c [0,2,4] + 6 * c [0,1,4]

noncomputable def JT (s : ℤ) (w : Finset ℤ) : ℚ :=
  5 * HC 1 [0] s w + 2 * HC 5 [0] s w + HC 7 [0] s w

noncomputable def JT2 (s : ℤ) (w : Finset ℤ) : ℚ :=
  5 * HC 1 [0,1] s w + 2 * HC 5 [0,1] s w + HC 7 [0,1] s w

noncomputable def J6 (s : ℤ) (w : Finset ℤ) : ℚ :=
  2 * JG6 1 s w + JG6 2 s w - 4 * JT s w + JT2 s w

noncomputable def J7 (s : ℤ) (w : Finset ℤ) : ℚ :=
  2 * JG7 1 s w + JG7 2 s w + 5 * JT s w - 4 * JT2 s w

theorem long_supports (s : ℤ) (hs : 11 ≤ s) (w : Finset ℤ) :
    J6 s w = longSix s w ∧ J7 s w + 4 * J6 s w = longQ s w := by
  have ht (j : ℕ) (A : List ℤ) (ha : (offsets j A).all
      (fun a => decide (0 ≤ a ∧ a ≤ 10)) = true) : HC j A s w = 0 :=
    HC_short j A ha s hs w
  simp (disch := decide) only [J6, J7, JG6, JG7, JT, JT2, ht, longSix, longQ]
  have h1 : (offsets 2 [0,1,2,3,4,5]).toFinset = Ico 0 12 := by decide +kernel
  have h2 : (offsets 2 [0,1,2,3,4,5,6]).toFinset = Ico 0 14 := by decide +kernel
  have h3 : (offsets 7 [0,1]).toFinset = Ico 0 14 := by decide +kernel
  have h4 : (offsets 2 [0,2,3,4,5]).toFinset = hole 1 := by decide +kernel
  have h5 : (offsets 2 [0,1,3,4,5]).toFinset = hole 2 := by decide +kernel
  have h6 : (offsets 2 [0,1,2,4,5]).toFinset = hole 3 := by decide +kernel
  have h7 : (offsets 2 [0,1,2,3,5]).toFinset = hole 4 := by decide +kernel
  simp only [HC, h1, h2, h3, h4, h5, h6, h7]
  constructor <;> ring

end JSR.Gap
