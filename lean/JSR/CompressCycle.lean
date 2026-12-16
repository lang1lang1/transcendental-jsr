import JSR.GapRealization
import JSR.Intervening

/-! # Cutting a period at a double four

Read a full period starting at the preceding two. The same construction
works when that two is the only one in the period.
-/

namespace JSR.Gap
open Function Finset
open scoped Classical

variable {x y : Seq} {p q : ℕ} {i j : ℤ} {t : List ℤ}

lemma Separated.preceding (h : Separated x) (hi : Mark x i) :
    ∃ j, Mark x j ∧ nextMark x j = i := by
  have h1 : ¬ Mark x (i-1) := fun hh => h.disjoint _ hh (by simpa using hi)
  have hh : Mark x (i-4) ∨ Mark x (i-3) ∨ Mark x (i-2) ∨ Mark x (i-1) := by
    convert mark_in_four h.cover (i-4) using 3 <;> ring_nf
  have go (d : ℤ) (hd : 2 ≤ d) (hd' : d ≤ 4) (hm : Mark x (i-d))
      (hn : ∀ k, 1 ≤ k → k < d → ¬ Mark x (i-k)) :
      ∃ j, Mark x j ∧ nextMark x j = i := by
    have hg : GapAt x (i-d) d := by
      refine ⟨by omega,hm,by simpa using hi,fun a ha ha' => ?_⟩
      rw [show i-d+a = i-(d-a) by omega]
      exact hn _ (by omega) (by omega)
    exact ⟨_,hm,by rw [nextMark, gap_unique (h.gap _ hm) hg, sub_add_cancel]⟩
  by_cases h2 : Mark x (i-2)
  · exact go 2 le_rfl (by decide) h2 (by intro k hk hk'; rwa [show k = 1 by omega])
  by_cases h3 : Mark x (i-3)
  · apply go 3 (by decide) (by decide) h3
    intro k hk hk'
    rcases show k = 1 ∨ k = 2 by omega with rfl|rfl <;> assumption
  apply go 4 (by decide) le_rfl (by tauto)
  intro k hk hk'
  rcases show k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl <;> assumption

lemma read_between {i : ℤ} (h : Separated x) (hi : Mark x i) (hj : Mark x j) (hle : i ≤ j) :
    ∃ w, Occurs x w i ∧ w.sum = j-i := by
  by_cases he : i = j
  · exact ⟨[],hi,by simp [he]⟩
  have hg := h.gap i hi
  have hlt : i < nextMark x i := by unfold nextMark; have := hg.1; omega
  have hle' : nextMark x i ≤ j := by
    by_contra! hn
    unfold nextMark at hn
    exact hg.2.2.2 (j-i) (by omega) (by omega) (by rwa [add_sub_cancel])
  obtain ⟨w,hw,hs⟩ := read_between h (h.next hi) hj hle'
  exact ⟨step x i :: w, ⟨hg,hw⟩, by rw [List.sum_cons, hs, nextMark]; ring⟩
termination_by (j-i).toNat
decreasing_by omega

/-- A specified nonminimal edge period cannot end inside the initial
244, since it must return to a two. -/
private lemma prefix_length (h : Separated y) (hp : 0 < q)
    (hy : Periodic (pair y 1) (q : ℤ)) (hw : Occurs y [2,4,4] i) :
    10 ≤ (q:ℤ) := by
  simp only [Occurs] at hw
  have ha := hw.1
  have hb := hw.2.1
  have hc := hw.2.2.1
  have hm : Mark y (i+q) := by rw [periodic_mark hy i]; exact ha.2.1
  have hs : step y (i+q) = 2 := (periodic_step hy i).trans (gap_unique (h.gap _ ha.2.1) ha)
  have hb' := gap_unique (h.gap _ hb.2.1) hb
  have hc' := gap_unique (h.gap _ hc.2.1) hc
  have h2 : 2 < (q:ℤ) := by
    have hn : ¬ (q:ℤ) < 2 := fun hlt => ha.2.2.2 q (by omega) hlt hm
    have he : (q:ℤ) ≠ 2 := by intro he; rw [he] at hs; omega
    omega
  have h6 : 6 < (q:ℤ) := by
    have hn : ¬ (q:ℤ) < 6 := fun hlt =>
      hb.2.2.2 (q-2) (by omega) (by omega) (by rwa [show i+2+((q:ℤ)-2)=i+q by omega])
    have he : (q:ℤ) ≠ 6 := by intro he; rw [show i+q=i+2+4 by omega] at hs; omega
    omega
  by_contra! hn
  exact hc.2.2.2 (q-6) (by omega) (by omega) (by rwa [show i+2+4+((q:ℤ)-6)=i+q by omega])

lemma GapCycle.shorter (hy : GapCycle y q (2::4::4::t)) :
    ∃ (p : ℕ) (x : Seq), q = p+4 ∧ GapCycle x p (2::4::t) := by
  obtain ⟨i,hi⟩ := hy.read
  have hw := hy.sep.smallGaps hi
  simp only [smallGaps_cons] at hw
  have h : SmallGaps (2::4::t) := by simp only [smallGaps_cons]; tauto
  have hsum := hy.total
  have hn := hw.2.2.2.sum_nonneg
  simp only [List.sum_cons] at hsum
  obtain ⟨x,hx⟩ := realize_gaps (p := q-4) (by omega) h (by simp only [List.sum_cons]; omega)
  exact ⟨_,x,by omega,hx⟩

/-- Find and compress one cyclic double four. -/
theorem compress_cycle (hp : 0 < q) (hy : Periodic (pair y 1) (q : ℤ))
    (h1 : S y q 1 = 0) (h2 : S y q 2 = 0) (h3 : S y q 3 = 0)
    (h4 : S y q 4 = 0) (h5 : S y q 5 = 0) (hne : gapCount y q [4,4] ≠ 0) :
    ∃ t p x, Cut t ∧ q = p+4 ∧ GapCycle x p (2::4::t) ∧ GapCycle y q (2::4::4::t) := by
  have h := separated hp hy ⟨h1,h2⟩
  have ha : AllowedGaps y := fun _ hi => allowed_gaps hp hy h1 h2 h3 h4 h5 hi
  obtain ⟨i,hi⟩ : ∃ i, Occurs y [4,4] i := by
    by_contra! hn
    apply hne
    rw [gapCount_spec h]
    simp [count,block,hn]
  obtain ⟨j,hj,he⟩ := h.preceding (occurs_mark hi)
  simp only [Occurs] at hi
  have hh := gap_unique (h.gap _ hi.1.2.1) hi.1
  have hk := gap_unique (h.gap _ hi.2.1.2.1) hi.2.1
  have hl : step y (nextMark y (nextMark y j)) = 4 := by
    rw [he, nextMark, hh,hk]
  obtain ⟨h0,hm⟩ := double_four h ha hj (by rw [he,hh]) hl
  have he' : j+2 = i := by simpa [nextMark,h0] using he
  have hpre : Occurs y [2,4,4] j := by
    rw [Occurs, he']
    exact ⟨h0 ▸ h.gap j hj,hi⟩
  have hlen := prefix_length h hp hy hpre
  have hnext : Mark y (j+10) := by rw [show j+10=i+4+4 by omega]; exact hi.2.2
  have htwo : step y (j+10) = 2 := by
    rw [he] at hm
    simp only [nextMark,hh,hk] at hm
    rw [show j+10=i+4+4 by omega]
    exact hm
  have hend : Mark y (j+q) := by rw [periodic_mark hy j]; exact hj
  obtain ⟨t,ht,htot⟩ := read_between h hnext hend (by omega)
  have hc : Cut t := by
    cases t with
    | nil => exact .inl rfl
    | cons a u =>
      rw [Occurs] at ht
      have hfirst := gap_unique (h.gap _ hnext) ht.1
      have ha2 : a = 2 := by omega
      clear hfirst
      subst a
      cases u with
      | cons b u => exact .inr ⟨b,u,rfl⟩
      | nil =>
        simp only [List.sum_cons, List.sum_nil] at htot
        have hlast : nextMark y (j+10) = j+q := by rw [nextMark,htwo]; omega
        exact ((ha _ hnext).1 ⟨htwo, by rw [hlast, periodic_step hy j,h0]⟩).elim
  have hg : GapCycle y q (2::4::4::t) := by
    refine ⟨hp,hy,by simp only [List.sum_cons]; omega, ⟨j,?_⟩,h⟩
    exact read_append (w := [2,4,4]) hpre (by change Occurs y t (j+10); exact ht)
  obtain ⟨p,x,eq,hx⟩ := hg.shorter
  exact ⟨t,p,x,hc,eq,hx,hg⟩

end JSR.Gap
