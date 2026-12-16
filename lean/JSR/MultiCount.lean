import JSR.MultiDefs

/-! # Counting distinct exponential rates in a box

A single integer relation removes one dimension. Project a vector m
to the integral coordinates rₖ mᵢ − rᵢ mₖ for i distinct from k.
-/

open Finset
open scoped Classical
noncomputable section
namespace JSR.Multi

variable {ι : Type} [Fintype ι] {l : ι → ℝ} {r : ι → ℤ} {N D : ℕ}

def rates (l : ι → ℝ) (N : ℕ) : Finset ℝ := univ.image (wt (D := N) l)

private def project (r : ι → ℤ) (k : ι) (m : Box ι N) (i : ι) : ℤ :=
  r k * (m i).val - r i * (m k).val

private lemma project_eval (hr : weight l r = 0) (k : ι) (m : Box ι N) :
    weight l (project r k m) = (r k : ℝ) * wt l m := by
  calc
    weight l (project r k m) = (r k : ℝ) * wt l m - (m k).val * weight l r := by
      rw [weight, wt, weight, mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      simp only [project, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      ring
    _ = _ := by rw [hr, mul_zero, sub_zero]

omit [Fintype ι] in
private lemma project_bound (k i : ι) {K : ℕ} (hr : ∀ i, (r i).natAbs ≤ K) (m : Box ι N) :
    project r k m i ∈ Set.Icc (-(↑(2*K*N) : ℤ)) (↑(2*K*N) : ℤ) := by
  apply abs_le.mp
  refine (abs_sub _ _).trans ?_
  have h (a b : ι) : |r a * ((m b).val : ℤ)| ≤ (K : ℤ) * N := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_natAbs]
    exact_mod_cast Nat.mul_le_mul (hr a) (m b).isLt.le
  apply (add_le_add (h k i) (h i k)).trans
  push_cast
  exact le_of_eq (by ring)

theorem rates_card (h : Minimal l r) (k : ι) {K : ℕ} (hr : ∀ i, (r i).natAbs ≤ K)
    (N : ℕ) :
    (rates l N).card ≤ (4*K*N+1) ^ (Fintype.card ι - 1) := by
  choose m hm using fun w : rates l N =>
    show ∃ m : Box ι N, wt l m = w.val from
      (mem_image.mp w.property).imp (fun _ t => t.2)
  let J := {i : ι // i ≠ k}
  let S := Set.Icc (-(↑(2*K*N) : ℤ)) (↑(2*K*N) : ℤ)
  let f : rates l N → J → S := fun w i =>
    ⟨project r k (m w) i, project_bound k i hr (m w)⟩
  have hinj : Function.Injective f := by
    intro u v he
    have eq : project r k (m u) = project r k (m v) := by
      funext i
      by_cases hi : i = k
      · simp [hi,project]
      exact congrArg Subtype.val (congrFun he ⟨i,hi⟩)
    have e := congrArg (weight l) eq
    rw [project_eval h.2.2.1, project_eval h.2.2.1, hm, hm] at e
    exact Subtype.ext (mul_left_cancel₀ (by exact_mod_cast h.2.1 k) e)
  have hj : Fintype.card J = Fintype.card ι - 1 := by
    rw [show Fintype.card J = _ from Fintype.card_subtype_compl (fun i => i = k)]
    simp
  have hs : Fintype.card S = 4*K*N+1 := by
    rw [Fintype.card_Icc, Int.card_Icc]
    push_cast
    have he : (2:ℤ)*K*N+1 - -(2*K*N) = ((4*K*N+1 : ℕ) : ℤ) := by push_cast; ring
    rw [he, Int.toNat_natCast]
  have hb := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fun, hj, hs, Fintype.card_coe] at hb
  exact hb

theorem fewer_rates (h : Minimal l r) (k : ι) (C : ℝ) :
    ∃ D N : ℕ, 0 < D ∧ (∀ i, C * D < l i * N) ∧
      (rates l N).card < Fintype.card (Box ι D) := by
  obtain ⟨b, _, hb⟩ := exists_min_image univ l ⟨k, mem_univ _⟩
  obtain ⟨M,hM⟩ := exists_nat_gt (C / l b)
  rw [div_lt_iff₀ (h.1 b), mul_comm] at hM
  let K := univ.sup (fun i => (r i).natAbs)
  let d := Fintype.card ι - 1
  let D := (4*K*M+1)^d + 1
  have hD : 0 < D := Nat.succ_pos _
  have hr (i : ι) : (r i).natAbs ≤ K := le_sup (f := fun i => (r i).natAbs) (mem_univ i)
  refine ⟨D,M*D,hD,fun i => ?_,?_⟩
  · rw [Nat.cast_mul, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (hM.trans_le
      (mul_le_mul_of_nonneg_right (hb i (mem_univ _)) (by positivity))) (by positivity)
  · have hd : Fintype.card ι = d+1 :=
      (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨k⟩)).symm
    rw [Fintype.card_fun, Fintype.card_fin, hd]
    apply (rates_card h k hr _).trans_lt
    change (4*K*(M*D)+1)^d < D^(d+1)
    have hle : 4*K*(M*D)+1 ≤ (4*K*M+1)*D := by
      rw [add_mul, one_mul, mul_assoc (4*K) M D]
      omega
    refine (Nat.pow_le_pow_left hle d).trans_lt ?_
    rw [mul_pow, pow_succ, Nat.mul_comm (D^d)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos hD _)


private def entry (l : ι → ℝ) (c : ι → ℕ → ℕ → ℚ) (N : ℕ) (w : ℝ) (e : Box ι D) : ℚ :=
  ∑ m : Box ι N, if wt l m = w then ∏ i, c i (e i).val (m i).val else 0

private lemma block_eq (l : ι → ℝ) (c : ι → ℕ → ℕ → ℚ) (a : Box ι D → ℤ)
    (N : ℕ) (w : ℝ) :
    blockCoeff l c a N w = ∑ e, entry l c N w e * (a e : ℚ) := by
  simp only [entry, blockCoeff, jetCoeff, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  by_cases hm : wt l m = w
  · simp only [hm, ite_true, mul_comm]
  · simp [hm]

theorem cancel_rates (l : ι → ℝ) (c : ι → ℕ → ℕ → ℚ)
    (h : (rates l N).card < Fintype.card (Box ι D)) :
    ∃ a : Box ι D → ℤ, a ≠ 0 ∧ ∀ w, blockCoeff l c a N w = 0 := by
  let f := (rates l N).equivFin
  let A : Matrix (Fin (rates l N).card) (Box ι D) ℚ :=
    Matrix.of fun i e => entry l c N (f.symm i) e
  obtain ⟨a,ha,hA⟩ := Boettcher.exists_integral_kernel h A
  refine ⟨a, ha, fun w => ?_⟩
  by_cases hw : w ∈ rates l N
  · have he := congrFun hA (f ⟨w,hw⟩)
    simp only [Matrix.mulVec, A, Matrix.of_apply, dotProduct, Pi.zero_apply,
      Equiv.symm_apply_apply] at he
    rw [block_eq]
    exact he
  · have hm (m : Box ι N) : wt l m ≠ w :=
      fun he => hw (mem_image.mpr ⟨m,mem_univ _,he⟩)
    simp [blockCoeff,hm]

end JSR.Multi
