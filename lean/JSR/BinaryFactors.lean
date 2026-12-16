import JSR.Construction

/-!
# Nonnegative factorizations of the integral model

A unitriangular factor comes with a rank function. Its off-diagonal support
strictly increases rank, so no choice of a total ordering of tensor indices
is needed.
-/

open Matrix Finset
open scoped Kronecker
noncomputable section
namespace JSR.Binary

variable {α β I : Type*} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]
  [Fintype I] [DecidableEq I]

inductive Factors : Matrix α α ℤ → Prop where
  | perm (A : Matrix α α ℤ) (e : Equiv.Perm α)
      (he : ∀ i j, A i j = if e i = j then 1 else 0) : Factors A
  | tri (A : Matrix α α ℤ) (r : α → ℕ) (hp : ∀ i j, 0 ≤ A i j)
      (hd : ∀ i, A i i = 1) (ht : ∀ i j, A i j ≠ 0 → i = j ∨ r i < r j) : Factors A
  | mul {A B : Matrix α α ℤ} : Factors A → Factors B → Factors (A * B)

theorem Factors.one : Factors (1 : Matrix α α ℤ) :=
  .perm _ (Equiv.refl α) fun _ _ => Matrix.one_apply

theorem Factors.pow {A : Matrix α α ℤ} (h : Factors A) (n : ℕ) : Factors (A ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Factors.reindex {A : Matrix α α ℤ} (h : Factors A) (e : α ≃ β) :
    Factors (Matrix.reindex e e A) := by
  induction h with
  | perm A p hp =>
    refine .perm _ ((e.symm.trans p).trans e) fun i j => ?_
    change A (e.symm i) (e.symm j) = _
    by_cases h : p (e.symm i) = e.symm j
    · simp [hp, h]
    · simp [hp, h, ← e.eq_symm_apply]
  | tri A r hp hd ht =>
    refine .tri _ (r ∘ e.symm) (fun _ _ => hp _ _) (fun _ => hd _) fun i j h => ?_
    exact (ht (e.symm i) (e.symm j) h).imp_left (fun he => e.symm.injective he)
  | @mul A B _ _ ih ik =>
    change Factors (reindexAlgEquiv ℤ ℤ e (A * B))
    rw [map_mul]
    exact ih.mul ik

theorem Factors.kronLeft {A : Matrix α α ℤ} (h : Factors A) :
    Factors (A ⊗ₖ (1 : Matrix β β ℤ)) := by
  induction h with
  | perm A e he =>
    refine .perm _ (e.prodCongr (Equiv.refl β)) ?_
    rintro ⟨i,k⟩ ⟨j,l⟩
    by_cases h : k = l <;> simp [he, h]
  | tri A r hp hd ht =>
    refine .tri _ (fun x => r x.1) ?_ ?_ ?_
    · intro i j
      simp [Matrix.one_apply, mul_ite]
      split <;> simp [hp]
    · intro i
      simp [hd]
    · rintro ⟨i,k⟩ ⟨j,l⟩ h
      by_cases e : k = l
      · subst l
        simp only [kroneckerMap_apply, Matrix.one_apply_eq, mul_one] at h
        exact (ht _ _ h).imp_left fun h => by rw [h]
      · simp [Matrix.one_apply_ne e] at h
  | @mul A B _ _ ih ik =>
    simpa only [← mul_kronecker_mul, one_mul] using ih.mul ik

theorem Factors.kronRight {B : Matrix β β ℤ} (h : Factors B) :
    Factors ((1 : Matrix α α ℤ) ⊗ₖ B) := by
  have he : Matrix.reindex (Equiv.prodComm β α) (Equiv.prodComm β α)
      (B ⊗ₖ (1 : Matrix α α ℤ)) = (1 : Matrix α α ℤ) ⊗ₖ B := by
    ext x y
    exact mul_comm _ _
  rw [← he]
  exact h.kronLeft.reindex _

theorem Factors.kron {A : Matrix α α ℤ} {B : Matrix β β ℤ} (h : Factors A)
    (g : Factors B) : Factors (A ⊗ₖ B) := by
  simpa only [← mul_kronecker_mul, one_mul, mul_one] using h.kronLeft.mul g.kronRight

theorem perm_tensor (σ : Equiv.Perm I) (A : I → Matrix α α ℤ) (e : I → Equiv.Perm α)
    (he : ∀ i x y, A i x y = if e i x = y then 1 else 0) : Factors (tensor σ A) := by
  let p := (Equiv.piCongrRight (β₁ := fun _ : I => α) (β₂ := fun _ : I => α) e).trans
    (σ.arrowCongr (Equiv.refl α))
  refine .perm _ p fun x y => ?_
  rw [tensor_apply]
  have ep (i : I) : p x (σ i) = e i (x i) := by simp [p]
  split
  · subst y
    exact prod_eq_one fun i _ => by simp [he, ep]
  · rename_i h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    obtain ⟨i,rfl⟩ := σ.surjective j
    rw [ep] at hj
    exact prod_eq_zero (mem_univ i) (by simp [he, hj])

def placed (i : I) (A : Matrix α α ℤ) :=
  tensor (1 : Equiv.Perm I) (fun j => if j = i then A else 1)

theorem Factors.placed (i : I) {A : Matrix α α ℤ} (h : Factors A) :
    Factors (Binary.placed i A) := by
  induction h with
  | perm A e he =>
    refine perm_tensor _ _ (fun j => if j = i then e else 1) fun j x y => ?_
    by_cases hj : j = i <;> simp [hj, he, Matrix.one_apply]
  | tri A r hp hd ht =>
    refine .tri _ (fun x => r (x i)) ?_ ?_ ?_
    · intro x y
      apply prod_nonneg
      intro j _
      simp only [Equiv.Perm.one_apply]
      split
      · apply hp
      · simp [Matrix.one_apply]
        split <;> norm_num
    · intro x
      refine prod_eq_one fun j _ => ?_
      change (if j = i then A else 1) (x j) (x j) = 1
      split <;> simp [hd]
    · intro x y h
      have hn (j : I) := prod_ne_zero_iff.mp (show
          ∏ j, (if j = i then A else (1 : Matrix α α ℤ)) (x j) (y j) ≠ 0 from h)
          j (mem_univ _)
      rcases ht (x i) (y i) (by simpa using hn i) with h | h
      · left
        funext j
        by_cases hj : j = i
        · rwa [hj]
        · by_contra hne
          exact (hn j) (by simp [hj, hne])
      · exact Or.inr h
  | @mul A B _ _ ih ik =>
    have he : Binary.placed i (A * B) = Binary.placed i A * Binary.placed i B := by
      simp only [Binary.placed, tensor_mul, one_mul]
      congr 1
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [he]
    exact ih.mul ik

theorem factors_tensor (σ : Equiv.Perm I) (A : I → Matrix α α ℤ)
    (h : ∀ i, Factors (A i)) : Factors (tensor σ A) := by
  have aux (s : Finset I) :
      Factors (tensor σ (fun i => if i ∈ s then A i else 1)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [notMem_empty, ite_false]
      exact perm_tensor _ _ (fun _ => 1) fun _ _ _ => Matrix.one_apply
    | @insert i s hi ih =>
      have he := ((h i).placed i).mul ih
      rw [placed, tensor_mul, mul_one] at he
      apply Eq.mp _ he
      congr 2
      funext j
      by_cases e : j = i
      · subst j
        simp [hi]
      · simp [e]
        rfl
  simpa using aux univ


open Model JSR.Sym

/-- A nonzero entry of a symmetric power of a shear either preserves the
tensor word or strictly increases the number of occurrences of b. -/
def countSlot {m : ℕ} (b : Fin 2) (x : Sym.Index m) :=
  #{i | x i = b}

theorem countSlot_eq {m : ℕ} (b : Fin 2) {x y : Sym.Index m} (h : wt x = wt y) :
    countSlot b x = countSlot b y := by
  obtain ⟨σ, rfl⟩ := perm_of_wt h
  simp only [countSlot, card_filter]
  exact Equiv.sum_comp σ (fun i => if y i = b then 1 else 0)

theorem countSlot_lt {m : ℕ} {A : Two ℤ} {b : Fin 2}
    (ht : ∀ j, A b j ≠ 0 → j = b) {x y : Sym.Index m}
    (hn : ∏ i, A (x i) (y i) ≠ 0) (he : x ≠ y) :
    countSlot b x < countSlot b y := by
  have sub (i : Fin m) (h : x i = b) : y i = b :=
    ht _ (h ▸ prod_ne_zero_iff.mp hn i (mem_univ i))
  apply Finset.card_lt_card
  refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ _, sub i (mem_filter.mp hi).2⟩, ?_⟩
  intro hs
  apply he
  funext i
  have hr (h : y i = b) := (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ i,h⟩))).2
  specialize sub i
  omega

theorem sym_shear (m : ℕ) (A : Two ℤ) (b : Fin 2)
    (hp : ∀ i j, 0 ≤ A i j) (hd : ∀ i, A i i = 1) (ht : ∀ j, A b j ≠ 0 → j = b) :
    Factors (sym m A) := by
  refine .tri _ (fun k => countSlot b (rep k)) ?_ ?_ ?_
  · intro k l
    rw [sym_apply]
    exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => hp _ _
  · intro k
    rw [sym_apply, sum_eq_single (rep k)]
    · exact prod_eq_one fun _ _ => hd _
    · intro y hy he
      by_contra hn
      have h := countSlot_lt ht hn (Ne.symm he)
      exact h.ne (countSlot_eq b ((wt_rep k).trans (mem_filter.mp hy).2.symm))
    · simp
  · intro k l hn
    rw [sym_apply] at hn
    obtain ⟨y, hy, hn⟩ := exists_ne_zero_of_sum_ne_zero hn
    have he := (mem_filter.mp hy).2
    by_cases h : rep k = y
    · exact Or.inl ((wt_rep k).symm.trans ((congrArg wt h).trans he))
    · exact Or.inr ((countSlot_lt ht hn h).trans_eq (countSlot_eq b (he.trans (wt_rep l).symm)))

def upper (a : ℤ) : Two ℤ := !![1,a;0,1]
def lower (a : ℤ) : Two ℤ := !![1,0;a,1]

theorem sym_upper (m : ℕ) {a : ℤ} (ha : 0 ≤ a) : Factors (sym m (upper a)) := by
  refine sym_shear m _ 1 ?_ ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [upper, ha]
  · intro i
    fin_cases i <;> simp [upper]
  · intro j
    fin_cases j <;> simp [upper]

theorem sym_lower (m : ℕ) {a : ℤ} (ha : 0 ≤ a) : Factors (sym m (lower a)) := by
  refine sym_shear m _ 0 ?_ ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [lower, ha]
  · intro i
    fin_cases i <;> simp [lower]
  · intro j
    fin_cases j <;> simp [lower]

theorem sym_W (m : ℕ) : Factors (sym m (W ℤ)) := by
  have he : W ℤ = upper 1 * lower 1 := by norm_num [W, upper, lower, Matrix.mul_fin_two]
  rw [he, sym_mul]
  exact (sym_upper m (by decide)).mul (sym_lower m (by decide))

theorem sym_W_pow (m n : ℕ) : Factors (sym m (W ℤ ^ n)) := by
  induction n with
  | zero => rw [pow_zero, sym_one]; exact .one
  | succ n ih => rw [pow_succ, sym_mul]; exact ih.mul (sym_W m)

theorem sym_middle (m : ℕ) {c : ℤ} (hc : 0 < c) (s : Bool) :
    Factors (sym m (middle c s)) := by
  have he : 0 ≤ c - 1 := by omega
  cases s
  · have eq : middle c false = lower 1 * upper (c-1) * lower 1 := by
      simp [middle, upper, lower]
      omega
    rw [eq, sym_mul, sym_mul]
    exact ((sym_lower m (by decide)).mul (sym_upper m he)).mul (sym_lower m (by decide))
  · have eq : middle c true = upper 1 * lower (c-1) * upper 1 := by
      simp [middle, upper, lower]
    rw [eq, sym_mul, sym_mul]
    exact ((sym_upper m (by decide)).mul (sym_lower m he)).mul (sym_upper m (by decide))

theorem factors_group (j m : ℕ) {c : ℤ} (hc : 0 < c) (s : Bool) :
    Factors (group j m c s) := by
  apply factors_tensor
  intro i
  split
  · rw [wrap, sym_mul, sym_mul]
    exact (sym_W_pow m _).mul ((sym_middle m hc s).mul (sym_W_pow m _))
  · exact sym_W m

set_option synthInstance.maxSize 512 in
theorem factors_P {c : ℕ} (hc : 0 < c) (s : Bool) : Factors (evalPair P c s) := by
  have hc' : 0 < (c : ℤ) := by exact_mod_cast hc
  have hg : 0 < gamma (c : ℤ) := by unfold gamma; positivity
  rw [eval_P]
  exact (((factors_group 1 2 hc' s).kron (factors_group 2 1 hc' s)).kron
    (((factors_group 1 5 hg s).kron (factors_group 5 2 hg s)).kron
      (factors_group 7 1 hg s))).reindex numbering


theorem sym_one_ge_two (A : Two ℤ) (h : ∀ i j, 2 ≤ A i j) (k l : Fin 2) :
    2 ≤ sym 1 A k l := by
  rw [sym_apply]
  have hn (y : Sym.Index 1) (_ : y ∈ univ.filter (fun y => wt y = l)) :
      0 ≤ ∏ i, A (rep k i) (y i) := by
    exact prod_nonneg fun i _ => (by decide : (0 : ℤ) ≤ 2).trans (h _ _)
  apply le_trans _ (single_le_sum hn (show rep l ∈ univ.filter (fun y => wt y = l) by simp))
  simp [h]

theorem group_ge_two {c : ℤ} (hc : 0 < c) (s : Bool) (x y : Slot 2 1) :
    2 ≤ group 2 1 c s x y := by
  simp only [group, tensor_apply, Fin.prod_univ_two]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
  exact (sym_one_ge_two _ (wrap_pos _ hc s) _ _).trans
    (le_mul_of_one_le_right ((by decide : (0 : ℤ) ≤ 2).trans
      (sym_one_ge_two _ (wrap_pos _ hc s) _ _)) (sym_pos 1 W_pos _ _))

theorem integral_ge_two {c : ℤ} (hc : 0 < c) (s : Bool) (x y : Model.Index) :
    2 ≤ integral c s x y := by
  have hg : 0 < gamma c := by unfold gamma; positivity
  have hL := (group_ge_two hc s x.1.2 y.1.2).trans
    (le_mul_of_one_le_left (group_pos 2 1 hc s x.1.2 y.1.2).le
      (show 1 ≤ group 1 2 c s x.1.1 y.1.1 from group_pos 1 2 hc s _ _))
  exact hL.trans (le_mul_of_one_le_right ((by decide : (0 : ℤ) ≤ 2).trans hL)
    (mul_pos (mul_pos (group_pos 1 5 hg s _ _) (group_pos 5 2 hg s _ _))
      (group_pos 7 1 hg s _ _)))

theorem P_ge_two {c : ℕ} (hc : 0 < c) (s : Bool) (i j : Fin dim) :
    2 ≤ evalPair P c s i j := by
  rw [eval_P]
  exact integral_ge_two (by exact_mod_cast hc) s (numbering.symm i) (numbering.symm j)

end JSR.Binary
