import JSR.Radius
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Independence of the norm on the real matrix space -/

open Finset Filter
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
namespace JSR

variable {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι] [DecidableEq ι]

private theorem root_multiple (A : α → Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (c * maxNorm A n) ^ (1 / (n : ℝ))) atTop (𝓝 (jsr A)) := by
  have h : Tendsto (fun n : ℕ => c ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have hd : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simp_rw [Real.rpow_def_of_pos hc]
    simpa using ((tendsto_const_nhds (x := Real.log c)).mul hd).rexp
  simp_rw [Real.mul_rpow hc.le (maxNorm_nonneg A _)]
  simpa using h.mul (tendsto_jsr A)

/-- A fixed linear identification with any normed real vector space
preserves the limit. The norm used there need not be submultiplicative. -/
theorem tendsto_max_root_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : α → Matrix ι ι ℝ) (e : Matrix ι ι ℝ ≃ₗ[ℝ] E) :
    Tendsto (fun n : ℕ => univ.sup' univ_nonempty
      (fun w : Fin n → α => ‖e (wordProd A (List.ofFn w))‖ ^ (1 / (n : ℝ))))
      atTop (𝓝 (jsr A)) := by
  let : FiniteDimensional ℝ E := e.finiteDimensional
  let f := e.toContinuousLinearEquiv
  let a := ‖f.toContinuousLinearMap‖ + 1
  let b := ‖f.symm.toContinuousLinearMap‖ + 1
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (root_multiple A (inv_pos.mpr hb))
    (root_multiple A ha)
  · intro n
    obtain ⟨w,hw,he⟩ := exists_mem_eq_sup' univ_nonempty
      (fun v : Fin n → α => ‖wordProd A (List.ofFn v)‖)
    let M := wordProd A (List.ofFn w)
    apply le_trans _ (le_sup' (fun v : Fin n → α =>
      ‖e (wordProd A (List.ofFn v))‖ ^ (1 / (n : ℝ))) hw)
    refine Real.rpow_le_rpow (mul_nonneg (by positivity) (maxNorm_nonneg _ _)) ?_ (by positivity)
    rw [inv_mul_le_iff₀ hb, maxNorm,he]
    calc
      ‖M‖ = ‖f.symm (f M)‖ := by rw [f.symm_apply_apply]
      _ ≤ ‖f.symm.toContinuousLinearMap‖ * ‖f M‖ := f.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ b * ‖f M‖ := mul_le_mul_of_nonneg_right (by unfold b; simp) (norm_nonneg _)
  · intro n
    apply sup'_le
    intro w hw
    refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by positivity)
    exact (f.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul (by unfold a; simp)
      (le_sup' (fun v : Fin n → α => ‖wordProd A (List.ofFn v)‖) hw)
      (norm_nonneg _) ha.le)

end JSR
