import JSR.Radius
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Joint spectral radius is invariant under a common change of basis. -/

open Filter Matrix
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
namespace JSR

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype σ] [Nonempty σ] {A : σ → Matrix ι ι ℝ} {B : σ → Matrix κ κ ℝ}

theorem jsr_le_of_bound {c : ℝ} (hc : 0 < c)
    (h : ∀ w, ‖wordProd A w‖ ≤ c * ‖wordProd B w‖) : jsr A ≤ jsr B := by
  have hroot : Tendsto (fun n : ℕ => c ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have hd : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simp_rw [Real.rpow_def_of_pos hc]
    simpa using ((tendsto_const_nhds (x := Real.log c)).mul hd).rexp
  have hb := hroot.mul (tendsto_jsr B)
  rw [one_mul] at hb
  apply le_of_tendsto_of_tendsto (tendsto_jsr A) hb
  apply Eventually.of_forall
  intro n
  dsimp
  rw [← Real.mul_rpow hc.le (maxNorm_nonneg B n)]
  apply Real.rpow_le_rpow (maxNorm_nonneg A n) _ (by positivity)
  obtain ⟨w, hw, he⟩ := maxNorm_attained A n
  have hl := le_maxNorm B w
  rw [hw] at hl
  rw [he]
  exact (h w).trans (mul_le_mul_of_nonneg_left hl hc.le)

theorem jsr_le_of_algEquiv (e : Matrix ι ι ℝ ≃ₐ[ℝ] Matrix κ κ ℝ)
    (h : ∀ s, e (A s) = B s) : jsr B ≤ jsr A := by
  let L := e.toLinearEquiv.toLinearMap.toContinuousLinearMap
  have he (w : List σ) : e (wordProd A w) = wordProd B w := by
    simp [wordProd, map_list_prod, List.map_reverse, List.map_map, Function.comp_def, h]
  apply jsr_le_of_bound (show 0 < ‖L‖ + 1 by positivity)
  intro w
  rw [← he]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _))

theorem jsr_reindex (e : ι ≃ κ) (A : σ → Matrix ι ι ℝ) :
    jsr (fun s => reindex e e (A s)) = jsr A := by
  let f := reindexAlgEquiv ℝ ℝ e
  exact le_antisymm (jsr_le_of_algEquiv f fun _ => rfl)
    (jsr_le_of_algEquiv f.symm fun s => f.symm_apply_apply (A s))

variable {D : σ → Matrix ι ι ℝ}

theorem jsr_le_of_intertwine (C : (Matrix ι ι ℝ)ˣ) (h : ∀ s, D s * C = C * A s) :
    jsr D ≤ jsr A := by
  have he (w : List σ) : wordProd D w * C = C * wordProd A w := by
    induction w with
    | nil => simp
    | cons s w ih =>
      simp only [wordProd, List.map_cons, List.reverse_cons, List.prod_append,
        List.prod_cons, List.prod_nil, mul_one] at ih ⊢
      rw [mul_assoc, h, ← mul_assoc, ih, mul_assoc]
  apply jsr_le_of_bound (show 0 < ‖(C : Matrix ι ι ℝ)‖ * ‖(↑C⁻¹ : Matrix ι ι ℝ)‖ + 1 by positivity)
  intro w
  have hw := congrArg (· * (↑C⁻¹ : Matrix ι ι ℝ)) (he w)
  rw [mul_assoc, Units.mul_inv, mul_one] at hw
  rw [hw]
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _)

theorem jsr_similar {C : Matrix ι ι ℝ} (hc : IsUnit C) (h : ∀ s, D s * C = C * A s) :
    jsr D = jsr A := by
  refine le_antisymm (jsr_le_of_intertwine hc.unit h) (jsr_le_of_intertwine hc.unit⁻¹ ?_)
  intro s
  have he : D s * (↑hc.unit : Matrix ι ι ℝ) = hc.unit * A s := h s
  calc
    A s * ↑hc.unit⁻¹ = ↑hc.unit⁻¹ * (↑hc.unit * A s) * ↑hc.unit⁻¹ := by
      rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = _ := by rw [← he, ← mul_assoc, mul_assoc, Units.mul_inv, mul_one]

end JSR
