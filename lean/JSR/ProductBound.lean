import JSR.Finiteness
import JSR.Main

/-! # Growth of repeated words and strict nonattainment -/

open Filter
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
namespace JSR

def intProd {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Bool → Matrix ι ι ℤ)
    (w : List Bool) : Matrix ι ι ℤ := (w.map A).reverse.prod

variable {d : ℕ}

private theorem compare_roots {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {x : ℕ → E} {y : ℕ → F} {a b : ℝ}
    (hx : Tendsto (fun n : ℕ => ‖x n‖ ^ (1 / (n : ℝ))) atTop (𝓝 a))
    (hy : Tendsto (fun n : ℕ => ‖y n‖ ^ (1 / (n : ℝ))) atTop (𝓝 b))
    (he : ∀ n, L (x n) = y n) : b ≤ a := by
  have hroot : Tendsto (fun n : ℕ => (‖L‖+1) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have hd : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simp_rw [Real.rpow_def_of_pos (show 0 < ‖L‖ + 1 by positivity)]
    simpa using ((tendsto_const_nhds (x := Real.log (‖L‖+1))).mul hd).rexp
  have h := hroot.mul hx
  rw [one_mul] at h
  apply le_of_tendsto_of_tendsto hy h
  refine Eventually.of_forall fun n => ?_
  dsimp
  rw [← Real.mul_rpow (by positivity) (norm_nonneg _), ← he]
  exact Real.rpow_le_rpow (norm_nonneg _) ((L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _))) (by positivity)

theorem tendsto_const_jsr_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    Tendsto (fun n : ℕ => ‖A ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 (jsr (fun _ : Bool => A))) := by
  apply (tendsto_jsr (fun _ : Bool => A)).congr
  intro n
  obtain ⟨w, hw, he⟩ := maxNorm_attained (fun _ : Bool => A) n
  rw [he]
  change ‖(w.map (Function.const Bool A)).reverse.prod‖ ^ _ = _
  rw [List.map_const, List.reverse_replicate, List.prod_replicate, hw]

theorem tendsto_const_jsr (A : Mat d ℝ) :
    Tendsto (fun n : ℕ => ‖A ^ n‖ ^ (1 / (n : ℝ))) atTop (𝓝 (jsr (fun _ : Bool => A))) :=
  tendsto_const_jsr_matrix A

/-- The joint spectral radius of a constant real family equals the
spectral radius of its complexification. -/
theorem jsr_const_real {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℝ) :
    jsr (fun _ : Bool => M) = (spectralRadius ℂ (M.map Complex.ofRealHom)).toReal := by
  let N := M.map Complex.ofRealHom
  have he (n : ℕ) : Complex.ofRealHom.mapMatrix (M ^ n) = N ^ n := by
    exact map_pow _ _ _
  have hr := tendsto_const_jsr_matrix M
  obtain ⟨z, _, hz⟩ := spectrum.exists_nnnorm_eq_spectralRadius N
  have ht : spectralRadius ℂ N ≠ ⊤ := by rw [← hz]; exact ENNReal.coe_ne_top
  have hc : Tendsto (fun n : ℕ => ‖N ^ n‖ ^ (1 / (n : ℝ))) atTop
      (𝓝 (spectralRadius ℂ N).toReal) := by
    apply ((ENNReal.tendsto_toReal ht).comp
      (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius N)).congr
    intro n
    exact ENNReal.toReal_ofReal (by positivity)
  apply le_antisymm
  · apply compare_roots (Complex.reCLM.toLinearMap.mapMatrix.toContinuousLinearMap) hc hr
    intro n
    rw [← he]
    rfl
  · exact compare_roots (Complex.ofRealCLM.toLinearMap.mapMatrix.toContinuousLinearMap) hr hc he

theorem jsr_const_int (hd : 0 < d) (A : Mat d ℤ) :
    jsr (asReal (fun _ => A)) = rationalRadius (A.map (Int.castRingHom ℚ)) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have he : (A.map (Int.castRingHom ℝ)).map Complex.ofRealHom =
      (A.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
    ext i j
    simp
  change jsr (fun _ : Bool => A.map (Int.castRingHom ℝ)) = _
  rw [jsr_const_real, he, rationalRadius]

lemma word_pow {α : Type*} [Fintype α] [Nonempty α] (A : α → Mat d ℝ) (w : List α)
    (n : ℕ) : ‖wordProd A w ^ n‖ ≤ maxNorm A (n*w.length) := by
  suffices ∃ u : List α, u.length = n*w.length ∧ wordProd A u = wordProd A w ^ n by
    obtain ⟨u,hu,he⟩ := this
    rw [← hu, ← he]
    exact le_maxNorm A u
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih
    exact ⟨w ++ u, by simp [hu, Nat.succ_mul, add_comm], by rw [wordProd_append, he, pow_succ]⟩

lemma product_le {α : Type*} [Fintype α] [Nonempty α] (A : α → Mat d ℝ)
    {w : List α} (hw : 0 < w.length) :
    jsr (fun _ : Bool => wordProd A w) ≤ jsr A ^ w.length := by
  have htop : Tendsto (fun n : ℕ => n*w.length) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hw) tendsto_id
  apply le_of_tendsto_of_tendsto (tendsto_const_jsr (wordProd A w))
    (((tendsto_jsr A).comp htop).pow w.length)
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp
  rw [← Real.rpow_mul_natCast (maxNorm_nonneg A _), Nat.cast_mul,
    show 1 / ((n : ℝ) * w.length) * w.length = 1 / n by field_simp]
  exact Real.rpow_le_rpow (norm_nonneg _) (word_pow A w n) (by positivity)

theorem product_strict (hd : 0 < d) (A : Bool → Mat d ℤ)
    (ht : Transcendental ℚ (jsr (asReal A))) {w : List Bool} (hw : 0 < w.length) :
    rationalRadius ((intProd A w).map (Int.castRingHom ℚ)) ^ (1 / (w.length : ℝ)) <
      jsr (asReal A) := by
  refine lt_of_le_of_ne ?_ (fun h => ht (h ▸ algebraic_rationalRadius_root hd _ hw))
  rw [← jsr_const_int hd]
  have he : asReal (fun _ => intProd A w) = fun _ => wordProd (asReal A) w := by
    funext b
    change (Int.castRingHom ℝ).mapMatrix (intProd A w) = _
    rw [intProd, map_list_prod, List.map_reverse, List.map_map]
    rfl
  rw [he]
  apply (Real.rpow_le_rpow (jsr_nonneg _) (product_le (asReal A) hw) (by positivity :
      (0 : ℝ) ≤ 1 / w.length)).trans
  rw [one_div, Real.pow_rpow_inv_natCast (jsr_nonneg _) hw.ne']

theorem no_finiteness {c : ℕ} (hc : 0 < c) :
    ¬ HasFinitenessProperty (asRational (evalPair Model.P c)) (asRational_nonempty _) := by
  apply not_finiteness_of_transcendental (by decide)
  rw [rationalJSR_asRational, Model.formula hc]
  exact target_transcendental hc

end JSR
