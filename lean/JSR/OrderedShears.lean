import JSR.OrderedWords
import Mathlib.Data.Fin.Tuple.Sort

/-! # Factorization by row subtraction

Nonnegative integral two-by-two matrices of determinant one are products
of the two unit shears. In the tensor representation we also put the rank
order into ordinary triangular form using simultaneous permutations.
-/

open Matrix Finset JSR.Model JSR.Sym
noncomputable section
namespace JSR.Binary.Ordered

def shear (s : Bool) : Two ℤ := if s then upper 1 else lower 1

/-- Subtract a smaller row until the identity is reached. -/
theorem subtract_rows (a b g h : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hh : 0 ≤ h) (hd : a * h - b * g = 1) :
    ∃ w : List Bool, (w.map shear).prod = !![a,b;g,h] := by
  have h1 : 0 < a+b := by
    by_contra hn
    simp [show a = 0 by omega, show b = 0 by omega] at hd
  have h2 : 0 < g+h := by
    by_contra hn
    simp [show g = 0 by omega, show h = 0 by omega] at hd
  by_cases hp : g ≤ a ∧ h ≤ b
  · obtain ⟨w,hw⟩ := subtract_rows (a-g) (b-h) g h (by omega) (by omega) hg hh
      (by linear_combination hd)
    refine ⟨true :: w, ?_⟩
    rw [List.map_cons, List.prod_cons, hw]
    simp [shear, upper]
  by_cases hq : a ≤ g ∧ b ≤ h
  · obtain ⟨w,hw⟩ := subtract_rows a b (g-a) (h-b) ha hb (by omega) (by omega)
      (by linear_combination hd)
    refine ⟨false :: w, ?_⟩
    rw [List.map_cons, List.prod_cons, hw]
    simp [shear, lower]
  have hga : g < a := by
    by_contra hn
    have hle := mul_le_mul (show a ≤ g by omega) (show h ≤ b by omega) hh hg
    linarith
  have hle := mul_le_mul (show g+1 ≤ a by omega) (show b+1 ≤ h by omega)
    (by omega) ha
  have : b + g = 0 := by nlinarith
  have hb0 : b = 0 := by omega
  have hg0 : g = 0 := by omega
  rw [hb0, zero_mul, sub_zero] at hd
  have ha1 : a = 1 := by
    have he : 1 ≤ h := by omega
    nlinarith
  rw [ha1, one_mul] at hd
  refine ⟨[], ?_⟩
  rw [ha1, hd, hb0, hg0, List.map_nil, List.prod_nil]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl
termination_by (a+b+g+h).toNat
decreasing_by all_goals omega

theorem shears (A : Two ℤ) (hp : ∀ i j, 0 ≤ A i j) (hd : A.det = 1) :
    ∃ w : List Bool, (w.map shear).prod = A := by
  rw [det_fin_two] at hd
  obtain ⟨w,hw⟩ := subtract_rows _ _ _ _ (hp 0 0) (hp 0 1) (hp 1 0) (hp 1 1) hd
  refine ⟨w, hw.trans ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem sym_nonneg_SL (m : ℕ) (A : Two ℤ) (hp : ∀ i j, 0 ≤ A i j) (hd : A.det = 1) :
    Factors (sym m A) := by
  obtain ⟨w,rfl⟩ := shears A hp hd
  clear hp hd
  induction w with
  | nil => rw [List.map_nil, List.prod_nil, sym_one]; exact .one
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, sym_mul]
    apply Factors.mul _ ih
    cases a
    · exact sym_lower m (by decide)
    · exact sym_upper m (by decide)

private theorem ordered_group (j m : ℕ) {c : ℤ} (hc : 0 < c) (s : Bool) :
    Factors (group j m c s) := by
  apply factors_tensor
  intro i
  split
  · exact sym_nonneg_SL _ _ (fun a b => (by decide : (0 : ℤ) ≤ 2).trans
      (wrap_pos _ hc _ a b)) (det_wrap _ _ _)
  · exact sym_nonneg_SL _ _ (fun a b => (W_pos a b).le) det_W

set_option synthInstance.maxSize 512 in
theorem ordered_factors_P {c : ℕ} (hc : 0 < c) (s : Bool) :
    Factors (evalPair P c s) := by
  have hc' : 0 < (c : ℤ) := by exact_mod_cast hc
  have hg : 0 < gamma (c : ℤ) := by unfold gamma; positivity
  rw [eval_P]
  exact (((ordered_group 1 2 hc' s).kron (ordered_group 2 1 hc' s)).kron
    (((ordered_group 1 5 hg s).kron (ordered_group 5 2 hg s)).kron
      (ordered_group 7 1 hg s))).reindex numbering

variable {d : ℕ}

/-- A permutation or a nonnegative upper unitriangular matrix in the
actual numerical order of the alphabet. -/
def Ordinary (U : Mat d ℤ) : Prop :=
  (∃ e : Equiv.Perm (Fin d), ∀ i j, U i j = if e i = j then 1 else 0) ∨
  (∀ i j, 0 ≤ U i j) ∧ (∀ i, U i i = 1) ∧ (∀ i j, j < i → U i j = 0)

theorem Ordinary.factor {U : Mat d ℤ} (h : Ordinary U) : Factor U := by
  rcases h with ⟨e,he⟩ | ⟨hp,hd,ht⟩
  · exact .perm U e he
  · refine .tri U Fin.val hp hd (fun i j hij => ?_)
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inr h
    · exact Or.inl h
    · exact (hij (ht i j h)).elim

private def perm (e : Equiv.Perm (Fin d)) : Mat d ℤ :=
  Matrix.of fun i j => if e i = j then 1 else 0

private theorem unpermute (A : Mat d ℤ) (e : Equiv.Perm (Fin d)) :
    perm e.symm * (A.submatrix e e * perm e) = A := by
  ext i j
  simp only [perm, Matrix.mul_apply, of_apply, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, mul_ite, mul_one, mul_zero, submatrix_apply,
    Equiv.apply_symm_apply]
  simp [← e.eq_symm_apply, sum_ite_eq']

theorem ordinary_factorization {A : Mat d ℤ} (h : Factors A) :
    ∃ L : List (Mat d ℤ), (∀ U ∈ L, Ordinary U) ∧ L.prod = A := by
  induction h with
  | perm A e he =>
    refine ⟨[A], ?_, by simp⟩
    intro U hu
    rw [List.mem_singleton.mp hu]
    exact Or.inl ⟨e,he⟩
  | tri A r hp hd ht =>
    let e := Tuple.sort r
    refine ⟨[perm e.symm, A.submatrix e e, perm e], ?_, ?_⟩
    · intro U hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inl ⟨_, fun _ _ => rfl⟩
      · refine Or.inr ⟨fun _ _ => hp _ _, fun _ => hd _, ?_⟩
        intro i j hij
        by_contra hn
        have he := (ht (e i) (e j) hn).resolve_left (e.injective.ne hij.ne')
        exact he.not_ge (Tuple.monotone_sort r hij.le)
      · exact Or.inl ⟨_, fun _ _ => rfl⟩
    · simpa only [List.prod_cons, List.prod_nil, mul_one] using unpermute A e
  | mul _ _ ih ik =>
    obtain ⟨L,hL,rfl⟩ := ih
    obtain ⟨M,hM,rfl⟩ := ik
    exact ⟨L ++ M, fun U hu => (List.mem_append.mp hu).elim (hL U) (hM U), List.prod_append⟩

end JSR.Binary.Ordered
