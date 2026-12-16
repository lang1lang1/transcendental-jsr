import JSR.Tensor

/-! Symmetric powers in the basis of orbit sums, over an arbitrary commutative ring. -/

open Finset Matrix
noncomputable section
namespace JSR.Sym

variable {m : ℕ} {R : Type*} [CommRing R]

abbrev Index (m : ℕ) := Fin m → Fin 2

/-- Number of occurrences of the second coordinate. -/
def wt (x : Index m) : Fin (m+1) :=
  ⟨Fintype.card {i // x i = 1}, Nat.lt_succ_of_le
    ((Fintype.card_subtype_le _).trans (Fintype.card_fin _).le)⟩

def rep (k : Fin (m+1)) : Index m := fun i => if i.val < k.val then 1 else 0

@[simp] theorem wt_rep (k : Fin (m+1)) : wt (rep k) = k := by
  apply Fin.ext
  simp only [wt, Fintype.card_subtype]
  by_cases h : k.val < m
  · have e : univ.filter (fun i => rep k i = 1) = Iio (⟨k.val,h⟩ : Fin m) := by
      ext i
      simp [rep, Fin.lt_def]
    rw [e, Fin.card_Iio]
  · have hk : k.val = m := by omega
    simp [rep, hk]

theorem wt_comp (x : Index m) (σ : Equiv.Perm (Fin m)) : wt (x ∘ σ) = wt x := by
  apply Fin.ext
  simp only [wt, Fintype.card_subtype, card_filter]
  exact Equiv.sum_comp σ (fun i => if x i = 1 then 1 else 0)

theorem perm_of_wt {x y : Index m} (h : wt x = wt y) :
    ∃ σ : Equiv.Perm (Fin m), x = y ∘ σ := by
  have hc : Fintype.card {i // x i = 1} = Fintype.card {i // y i = 1} :=
    congrArg Fin.val h
  let e := Fintype.equivOfCardEq hc
  let f : {i // ¬ x i = 1} ≃ {i // ¬ y i = 1} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl (fun i => x i = 1),
      Fintype.card_subtype_compl (fun i => y i = 1), hc])
  refine ⟨Equiv.subtypeCongr e f, ?_⟩
  funext i
  by_cases hi : x i = 1
  · simp only [Function.comp_apply, Equiv.subtypeCongr, Equiv.trans_apply,
      Equiv.sumCompl_symm_apply_of_pos (p := fun j => x j = 1) hi, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.sumCompl_apply_inl]
    exact hi.trans (e ⟨i,hi⟩).property.symm
  · simp only [Function.comp_apply, Equiv.subtypeCongr, Equiv.trans_apply,
      Equiv.sumCompl_symm_apply_of_neg (p := fun j => x j = 1) hi, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.sumCompl_apply_inr]
    have hn : y (f ⟨i,hi⟩).val ≠ 1 := (f ⟨i,hi⟩).property
    omega

def power (m : ℕ) (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Index m) (Index m) R :=
  tensor 1 (fun _ => A)

/-- Column k is the sum of elementary tensors of weight k. -/
def basis (m : ℕ) (R : Type*) [CommRing R] : Matrix (Index m) (Fin (m+1)) R :=
  Matrix.of fun x k => if wt x = k then 1 else 0

def sym (m : ℕ) (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin (m+1)) (Fin (m+1)) R :=
  Matrix.of fun k l => (power m A * basis m R) (rep k) l

theorem power_basis (A : Matrix (Fin 2) (Fin 2) R) (x : Index m) (k : Fin (m+1)) :
    (power m A * basis m R) x k = ∑ y : Index m with wt y = k, ∏ i, A (x i) (y i) := by
  simp [mul_apply, basis, power, sum_filter, mul_ite]

theorem sym_apply (A : Matrix (Fin 2) (Fin 2) R) (k l : Fin (m+1)) :
    sym m A k l = ∑ y : Index m with wt y = l, ∏ i, A (rep k i) (y i) :=
  power_basis A _ _

theorem basis_mul (M : Matrix (Fin (m+1)) (Fin (m+1)) R) (x : Index m) (k : Fin (m+1)) :
    (basis m R * M) x k = M (wt x) k := by
  simp [Matrix.mul_apply, basis, ite_mul]

theorem intertwine (m : ℕ) (A : Matrix (Fin 2) (Fin 2) R) :
    power m A * basis m R = basis m R * sym m A := by
  ext x k
  rw [basis_mul, sym_apply, power_basis]
  obtain ⟨σ, hσ⟩ := perm_of_wt (wt_rep (wt x)).symm
  rw [sum_filter, sum_filter]
  refine Fintype.sum_equiv (σ.arrowCongr (Equiv.refl (Fin 2))) _ _ fun y => ?_
  have he : (σ.arrowCongr (Equiv.refl (Fin 2))) y = y ∘ σ.symm := rfl
  rw [he, wt_comp]
  split
  · exact Fintype.prod_equiv σ _ _ fun i => by
      rw [congrFun hσ i]
      simp
  · rfl

@[simp] theorem sym_one (m : ℕ) : sym m (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  have he : power m (1 : Matrix (Fin 2) (Fin 2) R) = 1 := tensor_one
  ext i j
  simp [sym, he, basis, Matrix.one_apply]

theorem sym_mul (m : ℕ) (A B : Matrix (Fin 2) (Fin 2) R) :
    sym m (A * B) = sym m A * sym m B := by
  have he : power m A * power m B = power m (A * B) := by
    simp [power, tensor_mul]
  ext i j
  change (power m (A * B) * basis m R) (rep i) j = _
  rw [← he, Matrix.mul_assoc, intertwine, ← Matrix.mul_assoc, intertwine,
    Matrix.mul_assoc, basis_mul, wt_rep]

theorem sym_isUnit (m : ℕ) {A : Matrix (Fin 2) (Fin 2) R} (h : IsUnit A) :
    IsUnit (sym m A) := by
  refine ⟨⟨sym m A, sym m (↑h.unit⁻¹), ?_, ?_⟩, rfl⟩
  · rw [← sym_mul, show A * (↑h.unit⁻¹ : Matrix _ _ _) = 1 from h.unit.val_inv, sym_one]
  · rw [← sym_mul, show (↑h.unit⁻¹ : Matrix _ _ _) * A = 1 from h.unit.inv_val, sym_one]

theorem sym_pos (m : ℕ) {A : Matrix (Fin 2) (Fin 2) ℤ} (h : ∀ i j, 0 < A i j)
    (k l : Fin (m+1)) : 0 < sym m A k l := by
  rw [sym_apply]
  exact sum_pos (fun _ _ => prod_pos fun _ _ => h _ _) ⟨rep l, by simp⟩

theorem sym_map {S : Type*} [CommRing S] (f : R →+* S) (m : ℕ)
    (A : Matrix (Fin 2) (Fin 2) R) : (sym m A).map f = sym m (A.map f) := by
  ext i j
  simp [sym_apply, map_sum, map_prod]

end JSR.Sym
