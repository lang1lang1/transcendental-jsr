import JSR.ProductBound

/-! # Preservation of growth by a nonnegative matrix cover -/

open Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace JSR.Binary

/-- Every row has the prescribed sum on each fiber of the column map. -/
def Covers {ι κ : Type*} [DecidableEq ι] [Fintype κ] (f : κ → ι)
    (B : Matrix κ κ ℤ) (A : Matrix ι ι ℤ) : Prop :=
  (∀ i j, 0 ≤ B i j) ∧ ∀ i j, ∑ k : κ, (if f k = j then B i k else 0) = A (f i) j

variable {ι κ : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {f : κ → ι}

omit [Fintype ι] in
theorem Covers.one (f : κ → ι) : Covers f (1 : Matrix κ κ ℤ) (1 : Matrix ι ι ℤ) := by
  constructor
  · intro i j
    rw [Matrix.one_apply]
    split <;> simp
  · intro i j
    rw [sum_eq_single i, Matrix.one_apply, Matrix.one_apply]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp

omit [DecidableEq κ] in
theorem Covers.mul {A A' : Matrix ι ι ℤ} {B B' : Matrix κ κ ℤ}
    (h : Covers f B A) (h' : Covers f B' A') : Covers f (B * B') (A * A') := by
  constructor
  · intro i j
    rw [Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (h.1 i k) (h'.1 k j)
  · intro i j
    have he (k : κ) : (if f k = j then (B * B') i k else 0) =
        ∑ l, B i l * (if f k = j then B' l k else 0) := by
      by_cases hk : f k = j <;> simp [hk, Matrix.mul_apply]
    simp_rw [he]
    rw [sum_comm, Matrix.mul_apply]
    simp_rw [← mul_sum, h'.2, ← h.2, sum_mul]
    rw [sum_comm (s := (univ : Finset ι))]
    apply sum_congr rfl
    intro k _
    simp [ite_mul, sum_ite_eq]

theorem Covers.intProd {A : Bool → Matrix ι ι ℤ} {B : Bool → Matrix κ κ ℤ}
    (h : ∀ s, Covers f (B s) (A s)) (w : List Bool) :
    Covers f (JSR.intProd B w) (JSR.intProd A w) := by
  induction w with
  | nil => simpa [JSR.intProd] using Covers.one f
  | cons s w ih =>
    simp only [JSR.intProd, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    exact ih.mul (h s)

variable {m d : ℕ}

private def entries (d : ℕ) : Mat d ℝ ≃L[ℝ] (Fin d → Fin d → ℝ) :=
  let e : Mat d ℝ ≃ₗ[ℝ] (Fin d → Fin d → ℝ) :=
    { toFun := fun M i j => M i j
      invFun := Matrix.of
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      left_inv := by intro M; rfl
      right_inv := by intro M; rfl }
  e.toContinuousLinearEquiv

private lemma cast_word (A : Bool → Mat d ℤ) (w : List Bool) :
    wordProd (asReal A) w = (intProd A w).map (Int.castRingHom ℝ) := by
  change _ = (Int.castRingHom ℝ).mapMatrix (intProd A w)
  rw [intProd, map_list_prod, List.map_reverse, List.map_map]
  rfl

private lemma compare_entries {A : Bool → Mat d ℤ} {B : Bool → Mat m ℤ} {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ w i j, |((intProd B w) i j : ℝ)| ≤
      c * ‖entries d (wordProd (asReal A) w)‖) :
    jsr (asReal B) ≤ jsr (asReal A) := by
  let a := ‖(entries d).toContinuousLinearMap‖
  let b := ‖(entries m).symm.toContinuousLinearMap‖
  have ha : 0 ≤ a := norm_nonneg (entries d).toContinuousLinearMap
  have hb : 0 ≤ b := norm_nonneg (entries m).symm.toContinuousLinearMap
  apply jsr_le_of_bound (show 0 < b * c * a + 1 by positivity)
  intro w
  let M := wordProd (asReal B) w
  let N := wordProd (asReal A) w
  have he : ‖entries m M‖ ≤ c * ‖entries d N‖ := by
    have ht := mul_nonneg hc (norm_nonneg (entries d N))
    refine (pi_norm_le_iff_of_nonneg ht).mpr fun i => ?_
    refine (pi_norm_le_iff_of_nonneg ht).mpr fun j => ?_
    unfold M
    rw [cast_word]
    exact h w i j
  calc
    ‖M‖ = ‖(entries m).symm (entries m M)‖ := by rw [ContinuousLinearEquiv.symm_apply_apply]
    _ ≤ b * ‖entries m M‖ := (entries m).symm.toContinuousLinearMap.le_opNorm _
    _ ≤ b * (c * ‖entries d N‖) := mul_le_mul_of_nonneg_left he hb
    _ ≤ b * (c * (a * ‖N‖)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((entries d).toContinuousLinearMap.le_opNorm _) hc) hb
    _ ≤ _ := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _)

private lemma entry_bound (A : Bool → Mat d ℤ) (w : List Bool) (i j : Fin d) :
    |((intProd A w) i j : ℝ)| ≤ ‖entries d (wordProd (asReal A) w)‖ := by
  rw [cast_word]
  let M := entries d ((intProd A w).map (Int.castRingHom ℝ))
  exact (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)

theorem Covers.jsr {f : Fin m → Fin d} {A : Bool → Mat d ℤ} {B : Bool → Mat m ℤ}
    (hf : Function.Surjective f) (h : ∀ s, Covers f (B s) (A s)) :
    JSR.jsr (asReal B) = JSR.jsr (asReal A) := by
  apply le_antisymm
  · apply compare_entries (show (0 : ℝ) ≤ 1 by norm_num)
    intro w i j
    have hw := Covers.intProd h w
    have he : JSR.intProd B w i j ≤ JSR.intProd A w (f i) (f j) := by
      rw [← hw.2]
      apply le_trans _ (single_le_sum (f := fun k => if f k = f j then JSR.intProd B w i k else 0)
        (fun k _ => by split; exact hw.1 _ _; exact le_rfl) (mem_univ j))
      simp
    have hb : (0 : ℝ) ≤ JSR.intProd B w i j := by exact_mod_cast hw.1 i j
    rw [one_mul, abs_of_nonneg hb]
    exact (Int.cast_le.mpr he).trans ((le_abs_self _).trans (entry_bound A w _ _))
  · apply compare_entries (show (0 : ℝ) ≤ m by positivity)
    intro w i j
    obtain ⟨i,rfl⟩ := hf i
    have hw := Covers.intProd h w
    rw [← hw.2, Int.cast_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hc : ∀ k : Fin m, |((if f k = j then JSR.intProd B w i k else 0 : ℤ) : ℝ)| ≤
        ‖entries m (wordProd (asReal B) w)‖ := by
      intro k
      split
      · exact entry_bound B w i k
      · simp
    exact (sum_le_sum (s := univ) (fun k _ => hc k)).trans (by simp)

theorem Covers.radius {f : Fin m → Fin d} {A : Mat d ℤ} {B : Mat m ℤ}
    (hf : Function.Surjective f) (h : Covers f B A) (hm : 0 < m) (hd : 0 < d) :
    rationalRadius (B.map (Int.castRingHom ℚ)) = rationalRadius (A.map (Int.castRingHom ℚ)) := by
  rw [← jsr_const_int hm, ← jsr_const_int hd]
  exact Covers.jsr hf (fun _ => h)

end JSR.Binary
