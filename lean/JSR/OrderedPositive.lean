import JSR.OrderedLift

/-! # Growth under two distinct translations

A nonempty set invariant under a nonzero translation modulo a prime is
the full set of residues. This yields eventual positivity by the direct
translation argument for the cyclic lift.
-/

open Matrix Finset
open scoped Pointwise
noncomputable section
namespace JSR.Binary.Ordered

variable {ℓ d : ℕ} [NeZero ℓ]

theorem invariant_full (hp : ℓ.Prime) (S : Finset (ZMod ℓ)) (hs : S.Nonempty)
    (t : ZMod ℓ) (ht : t ≠ 0) (h : ∀ x ∈ S, x + t ∈ S) : S = univ := by
  let _ : Fact ℓ.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := hs
  have hi (n : ℕ) : x + (n : ZMod ℓ) * t ∈ S := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact h _ ih
  refine eq_univ_of_forall (fun y => ?_)
  have hy := hi ((y-x)/t).val
  rwa [ZMod.natCast_zmod_val, div_mul_cancel₀ _ ht, add_sub_cancel] at hy

theorem two_translates (hp : ℓ.Prime) (S D T : Finset (ZMod ℓ))
    (hs : S.Nonempty) (hd : 2 ≤ D.card) (h : S + D ⊆ T) :
    min ℓ (S.card + 1) ≤ T.card := by
  by_cases hn : T.card ≤ S.card
  · have he (a : ZMod ℓ) (ha : a ∈ D) : S.image (· + a) = T := by
      apply eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
        exact h (mem_add.mpr ⟨x,hx,a,ha,rfl⟩)
      · rw [card_image_of_injective _ (fun _ _ => add_right_cancel)]
        exact hn
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hd
    have hall : S = univ := by
      refine invariant_full hp S hs (a-b) (sub_ne_zero.mpr hab) (fun x hx => ?_)
      have hy := mem_image_of_mem (f := (· + a)) hx
      rw [he a ha, ← he b hb] at hy
      obtain ⟨y,hy,hxy⟩ := mem_image.mp hy
      rw [← add_sub_assoc, ← hxy, add_sub_cancel_right]
      exact hy
    have hcard : T.card = ℓ := by
      rw [← he a ha, card_image_of_injective _ (fun _ _ => add_right_cancel),
        hall, card_univ, ZMod.card]
    rw [hcard]
    exact min_le_left ..
  · omega

variable (V : Bool → Fin d → List (Fin d))

theorem reach_bound (hp : ℓ.Prime) (hlen : ∀ s i, (V s i).length < ℓ)
    (hnum : ∀ s i j, 2 ≤ (V s i).count j) (w : List Bool) (hw : 0 < w.length)
    (i : Fin d) (x : ZMod ℓ) (j : Fin d) :
    min ℓ (w.length + 1) ≤ (reach V w i x j).card := by
  have hsingle (s : Bool) (i : Fin d) (x : ZMod ℓ) (j : Fin d) :
      2 ≤ (reach V [s] i x j).card := by
    rw [reach_one, row_card _ (hlen _ _)]
    exact hnum _ _ _
  have hℓ := hp.two_le
  induction w with
  | nil => simp at hw
  | cons s w ih =>
    by_cases hw : 0 < w.length
    · specialize ih hw
      have hn : (reach V w i x j).Nonempty := card_pos.mp (by omega)
      apply le_trans _ (two_translates hp _ _ _ hn (hsingle s j 0 j) (reach_add V s w i x j))
      rw [List.length_cons]
      omega
    · have he : w = [] := List.length_eq_zero_iff.mp (by omega)
      subst w
      exact (min_le_right ..).trans (hsingle s i x j)

theorem positive (hp : ℓ.Prime) (hlen : ∀ s i, (V s i).length < ℓ)
    (hnum : ∀ s i j, 2 ≤ (V s i).count j) (w : List Bool) (hw : ℓ - 1 ≤ w.length) :
    StrictlyPositive (intProd (fun s => B ℓ (V s)) w) := by
  let e := (reverseResidue d ℓ).trans (numbering d ℓ)
  have he : intProd (fun s => B ℓ (V s)) w =
      reindexAlgEquiv ℤ ℤ e (intProd (fun s => lift ℓ (V s)) w) := by
    simp_rw [B_eq]
    rw [intProd, intProd, map_list_prod, List.map_reverse, List.map_map]
    rfl
  rw [he]
  intro i j
  let I := e.symm i
  let J := e.symm j
  have hℓ := hp.two_le
  have h := reach_bound V hp hlen hnum w (by omega) I.1 I.2 J.1
  rw [min_eq_left (by omega)] at h
  have hall : reach V w I.1 I.2 J.1 = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rwa [card_univ, ZMod.card]
  have hm : J.2 ∈ reach V w I.1 I.2 J.1 := by rw [hall]; exact mem_univ _
  exact (mem_filter.mp hm).2

end JSR.Binary.Ordered
