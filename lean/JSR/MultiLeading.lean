import JSR.MultiDefs

/-! # A face of the support with one free coordinate

Move the weight of the chosen coordinate to a second coordinate with
the same sign in the minimal integer relation. The new linear form is
nonnegative, has one zero coefficient, and respects all rate equalities.
-/

noncomputable section
open Function Finset
open scoped Classical
namespace JSR.Multi

variable {ι : Type} [Fintype ι] {l : ι → ℝ} {r : ι → ℤ} {k : ι} {D N : ℕ}

structure Face (l : ι → ℝ) (k : ι) (v : ι → ℝ) : Prop where
  zero : v k = 0
  pos : ∀ i, i ≠ k → 0 < v i
  preserve : ∀ z : ι → ℤ, weight l z = 0 → weight v z = 0

theorem exists_face (h : Minimal l r) (hs : ∃ i, i ≠ k ∧ 0 < r i * r k) :
    ∃ v, Face l k v := by
  obtain ⟨j,hj,hjk⟩ := hs
  have hp : 0 < (r j : ℝ) * (r k : ℝ) := by exact_mod_cast hjk
  have hr : (r j : ℝ) ≠ 0 := by exact_mod_cast h.2.1 j
  let a := l k * (r k : ℝ) / (r j : ℝ)
  have ha : 0 < a := by
    have e : a = l k * ((r j : ℝ) * (r k : ℝ)) / (r j : ℝ)^2 := by
      unfold a
      field_simp
    rw [e]
    exact div_pos (mul_pos (h.1 k) hp) (sq_pos_of_ne_zero hr)
  let v := fun i => (l i - (if k = i then l k else 0)) + (if j = i then a else 0)
  refine ⟨v, by simp [v,hj], fun i hi => ?_, fun z hz => ?_⟩
  · simp only [v, Ne.symm hi, ite_false, sub_zero]
    split <;> linarith [h.1 i]
  · have hc : (z k : ℝ) * (r j : ℝ) = (z j : ℝ) * (r k : ℝ) := by
      exact_mod_cast h.2.2.2 z hz k j
    simp only [weight] at hz ⊢
    simp only [v, add_mul, sub_mul, ite_mul, zero_mul, sum_add_distrib, sum_sub_distrib,
      Fintype.sum_ite_eq, hz, a]
    field_simp
    linear_combination -l k * hc

def offAxis (l : ι → ℝ) (k : ι) (e : Box ι D) : ℝ := wt l e - l k * (e k).val

theorem offAxis_add (l : ι → ℝ) (k : ι) (e : Box ι D) :
    offAxis l k e + l k * (e k).val = wt l e := sub_add_cancel _ _

theorem offAxis_eq {e : Box ι D} {m : Box ι N} (l : ι → ℝ)
    (he : ∀ i, i ≠ k → (e i).val = (m i).val) : offAxis l k e = offAxis l k m := by
  simp only [offAxis,wt,← sum_erase_eq_sub (mem_univ k)]
  exact sum_congr rfl fun i hi => by rw [he _ (mem_erase.mp hi).1]

private def diff (k : ι) (e : Box ι D) (m : Box ι N) (s t : ℕ) (i : ι) : ℤ :=
  (e i).val - (m i).val + (if k = i then ((s : ℤ) - (e k).val - t + (m k).val) else 0)

private lemma weight_diff (v : ι → ℝ) (k : ι) (e : Box ι D) (m : Box ι N) (s t : ℕ) :
    weight v (diff k e m s t) =
      (offAxis v k e + v k * s) - (offAxis v k m + v k * t) := by
  simp only [weight, diff, Int.cast_add, Int.cast_sub, Int.cast_natCast, apply_ite Int.cast,
    Int.cast_zero, mul_add, mul_sub, mul_ite, mul_zero, sum_add_distrib,
    sum_sub_distrib,Fintype.sum_ite_eq, offAxis,wt]
  ring

variable {v : ι → ℝ}

theorem Face.same (h : Face l k v) {e : Box ι D} {m : Box ι N} {s t : ℕ}
    (he : offAxis l k e + l k * s = offAxis l k m + l k * t) : wt v e = wt v m := by
  have hz := h.preserve (diff k e m s t) (by rw [weight_diff, he, sub_self])
  simpa [weight_diff,offAxis,h.zero,sub_eq_zero] using hz

theorem offAxis_unique (h : Minimal l r) {e m : Box ι D} (he : offAxis l k e = offAxis l k m)
    (hk : (e k).val = (m k).val) : e = m := by
  have hz : weight l (diff k e m 0 0) = 0 := by rw [weight_diff,he,sub_self]
  funext i
  apply Fin.ext
  by_cases hi : k = i
  · exact hi ▸ hk
  have hc := h.2.2.2 _ hz i k
  have hd : diff k e m 0 0 k = 0 := by simp [diff,hk]
  rw [hd,zero_mul] at hc
  have hi' := (mul_eq_zero.mp hc).resolve_right (h.2.1 k)
  simpa [diff,hi,sub_eq_zero] using hi'

theorem Face.strict (h : Face l k v) {e : Box ι D} {m : Box ι N}
    (hle : ∀ i, (e i).val ≤ (m i).val) (hv : wt v m ≤ wt v e) :
    ∀ i, i ≠ k → (e i).val = (m i).val := by
  intro i hi
  by_contra hne
  apply (not_lt_of_ge hv)
  apply sum_lt_sum
  · intro j _
    have hj : 0 ≤ v j := by
      by_cases h' : j = k
      · rw [h',h.zero]
      exact (h.pos j h').le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle j) hj
  · exact ⟨i,mem_univ _,mul_lt_mul_of_pos_left (by exact_mod_cast (hle i).lt_of_ne hne) (h.pos i hi)⟩


variable {X : ι → ℕ → ℂ} {c : ι → ℕ → ℕ → ℚ} {a : Box ι D → ℤ} {b : Box ι D}

/-- Among terms of least modified weight, choose one of least weight off the chosen axis. -/
structure Initial (v l : ι → ℝ) (k : ι) (a : Box ι D → ℤ) (b : Box ι D) : Prop where
  nz : a b ≠ 0
  least : ∀ e, a e ≠ 0 → wt v b ≤ wt v e
  first : ∀ e, a e ≠ 0 → wt v e = wt v b → offAxis l k b ≤ offAxis l k e

theorem initial_exists (v l : ι → ℝ) (k : ι) (ha : a ≠ 0) :
    ∃ b, Initial v l k a b := by
  let S := univ.filter (fun e => a e ≠ 0)
  obtain ⟨e,he⟩ := Function.ne_iff.mp ha
  obtain ⟨d,hd,hd'⟩ := exists_min_image S (wt v) ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  obtain ⟨b,hb,hb'⟩ := exists_min_image (S.filter fun e => wt v e = wt v d)
    (offAxis l k) ⟨d,mem_filter.mpr ⟨hd,rfl⟩⟩
  obtain ⟨hs,heq⟩ := mem_filter.mp hb
  refine ⟨b,(mem_filter.mp hs).2, fun i hi => heq.trans_le
    (hd' i (mem_filter.mpr ⟨mem_univ _,hi⟩)), fun i hi hv => ?_⟩
  exact hb' _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,hv.trans heq⟩)

def layer (l : ι → ℝ) (k : ι) (a : Box ι D → ℤ) (b : Box ι D) : Finset (Box ι D) :=
  univ.filter fun e => a e ≠ 0 ∧ ∃ s : ℕ, offAxis l k e = offAxis l k b + l k * s

def part (l : ι → ℝ) (c : ι → ℕ → ℕ → ℚ) (a : Box ι D → ℤ) (w : ℝ)
    (e : Box ι D) (m : Box ι N) : ℚ :=
  if wt l m = w then (a e : ℚ) * ∏ i, c i (e i).val (m i).val else 0

private lemma part_support (h : Minimal l r) (hv : Face l k v) (hb : Initial v l k a b)
    (hj : ∀ i, Jet (l i) (X i) (c i)) {z : ℕ} {e : Box ι D} {m : Box ι N}
    (hp : part l c a (offAxis l k b + l k * z) e m ≠ 0) :
    e ∈ layer l k a b ∧ (∀ i, i ≠ k → (e i).val = (m i).val) ∧
      offAxis l k e + l k * (m k).val = offAxis l k b + l k * z := by
  have ha : a e ≠ 0 := fun he => hp (by simp [part,he])
  have hw : wt l m = offAxis l k b + l k * z := by
    by_contra hn
    exact hp (by simp [part,hn])
  have hle (i : ι) : (e i).val ≤ (m i).val := by
    by_contra! hn
    have hz : ∏ j, c j (e j).val (m j).val = 0 :=
      prod_eq_zero (mem_univ i) ((hj i).1 _ _ hn)
    exact hp (by simp [part,hz])
  have hm := hv.same ((offAxis_add l k m).trans hw)
  have hc := hv.strict hle (hm.trans_le (hb.least e ha))
  have he : wt v e = wt v b := by
    have h' := offAxis_eq v hc
    simpa [offAxis,hv.zero,hm] using h'
  have he' : offAxis l k e + l k * (m k).val = offAxis l k b + l k * z := by
    rw [offAxis_eq l hc,offAxis_add,hw]
  have hmz : (m k).val ≤ z := by
    have h1 : l k * (m k).val ≤ l k * z := by linarith [hb.first e ha he]
    exact_mod_cast (le_of_mul_le_mul_left h1 (h.1 k))
  refine ⟨mem_filter.mpr ⟨mem_univ _,ha,z-(m k).val,?_⟩,hc,he'⟩
  rw [Nat.cast_sub hmz]
  linarith

private lemma part_sum (h : Minimal l r) (hv : Face l k v) (hb : Initial v l k a b)
    (hj : ∀ i, Jet (l i) (X i) (c i)) {z : ℕ} (hd : D ≤ N) (hz : z < N)
    {e : Box ι D} {s : ℕ} (hs : offAxis l k e = offAxis l k b + l k * s) :
    (∑ m : Box ι N, part l c a (offAxis l k b + l k * z) e m) =
      if s ≤ z then (a e : ℚ) * c k (e k).val (z-s) else 0 := by
  have unique (m : Box ι N) (hp : part l c a (offAxis l k b + l k * z) e m ≠ 0) :
      s + (m k).val = z := by
    have he := (part_support h hv hb hj hp).2.2
    have he' : l k * ((s : ℝ) + (m k).val) = l k * z := by linarith
    exact_mod_cast mul_left_cancel₀ (h.1 k).ne' he'
  split
  next hsz =>
    let m : Box ι N := fun i =>
      if i = k then ⟨z-s, by omega⟩ else ⟨(e i).val, (e i).isLt.trans_le hd⟩
    have mk : (m k).val = z-s := by simp [m]
    have me (i : ι) (hi : i ≠ k) : (e i).val = (m i).val := by simp [m,hi]
    rw [sum_eq_single_of_mem m (mem_univ _)]
    · have hw : wt l m = offAxis l k b + l k * z := by
        rw [← offAxis_add l k m, ← offAxis_eq l me, hs, mk, Nat.cast_sub hsz]
        ring
      rw [part,ite_eq_left hw,prod_eq_single_of_mem k (mem_univ _),mk]
      intro i _ hi
      rw [← me i hi,(hj i).2.1]
    · intro m' _ hn
      by_contra hp
      apply hn
      funext i
      apply Fin.ext
      by_cases hi : i = k
      · subst i
        have hu := unique _ hp
        omega
      exact ((part_support h hv hb hj hp).2.1 i hi).symm.trans (me i hi)
  next hsz =>
    apply sum_eq_zero
    intro m _
    by_contra hp
    have hu := unique _ hp
    omega

private lemma block_layer (h : Minimal l r) (hv : Face l k v) (hb : Initial v l k a b)
    (hj : ∀ i, Jet (l i) (X i) (c i)) (z N : ℕ) :
    blockCoeff l c a N (offAxis l k b + l k * z) =
      ∑ e : layer l k a b, ∑ m : Box ι N, part l c a (offAxis l k b + l k * z) e m := by
  rw [Finset.sum_coe_sort (f := fun e : Box ι D =>
    ∑ m : Box ι N, part l c a (offAxis l k b + l k * z) e m)]
  let w := offAxis l k b + l k * z
  change blockCoeff l c a N w = ∑ e ∈ layer l k a b, ∑ m : Box ι N, part l c a w e m
  rw [sum_subset (subset_univ (layer l k a b)) (by
    intro e _ he
    exact sum_eq_zero fun m _ => by
      by_contra hp
      exact he (part_support h hv hb hj hp).1)]
  rw [sum_comm, blockCoeff]
  apply sum_congr rfl
  intro m _
  by_cases he : wt l m = w <;> simp [jetCoeff,part,he]

/-- Every nonzero polynomial has a fixed, nonvanishing rate coefficient
in all sufficiently large truncations. -/
theorem survives (h : Minimal l r) (hs : ∃ i, i ≠ k ∧ 0 < r i * r k)
    (hj : ∀ i, Jet (l i) (X i) (c i)) (hf : Free (c k)) (ha : a ≠ 0) :
    ∃ w : ℝ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N → blockCoeff l c a N w ≠ 0 := by
  obtain ⟨v,hv⟩ := exists_face h hs
  obtain ⟨b,hb⟩ := initial_exists v l k ha
  let J := layer l k a b
  have he (e : J) : ∃ s : ℕ, offAxis l k e.val = offAxis l k b + l k * s :=
    (mem_filter.mp e.property).2.2
  choose s hs using he
  have hn : (fun e : J => a e.val) ≠ 0 := by
    have hm : b ∈ J := mem_filter.mpr ⟨mem_univ _,hb.nz,0,by simp⟩
    intro hz
    exact hb.nz (congrFun hz ⟨b,hm⟩)
  have hi : Injective (fun e : J => ((e.val k).val,s e)) := by
    intro u v heq
    obtain ⟨h1,h2⟩ := Prod.mk.inj heq
    exact Subtype.ext (offAxis_unique h (by rw [hs u,hs v,h2]) h1)
  obtain ⟨z,hz⟩ := hf (fun e : J => a e.val) (fun e => (e.val k).val) s hi hn
  refine ⟨offAxis l k b + l k * z, max D (z+1), fun N hN => ?_⟩
  rw [block_layer h hv hb hj]
  refine ne_of_eq_of_ne (sum_congr rfl ?_) hz
  intro e _
  exact part_sum h hv hb hj (le_of_max_le_left hN) (le_of_max_le_right hN) (hs e)

end JSR.Multi
