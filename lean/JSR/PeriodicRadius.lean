import JSR.ProductBound

/-!
# Spectral radius of every periodic product

A realization has bounded logarithmic distortion over arbitrary words.
For a periodic word, repetition makes the main term exactly additive.
The Gelfand formula then gives the spectral radius of the individual product.
-/

noncomputable section
open Filter Function Finset
open scoped Topology Matrix.Norms.L2Operator
namespace JSR
namespace Path

variable {x : ℤ → Bool} {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : Bool → Matrix ι ι ℝ} {z : ℝ}

theorem segment_add (x : ℤ → Bool) (l : ℤ) (m n : ℕ) :
    segment x l (m + n) = segment x l m ++ segment x (l + m) n := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    rw [← Nat.add_assoc, segment_succ, ih, segment_succ, List.append_assoc,
      Nat.cast_add, add_assoc]

theorem D_repeat (hx : Periodic x (p : ℤ)) (t : ℝ) (n : ℕ) :
    D t x (n*p) = (n : ℝ) * D t x p := by
  induction n with
  | zero => simp [D]
  | succ n ih =>
    have h : Periodic (L t x) (↑(n*p) : ℤ) := by
      rw [Nat.cast_mul]
      exact (periodic_L hx t).int_mul _
    unfold D at ih ⊢
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    exact sum_congr rfl fun i _ => by rw [Nat.cast_add, add_comm, h _]

theorem wordProd_repeat (hx : Periodic x (p : ℤ)) (A : Bool → Matrix ι ι ℝ) (n : ℕ) :
    wordProd A (segment x 0 (n*p)) = wordProd A (segment x 0 p) ^ n := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    have h : Periodic x (↑(n*p) : ℤ) := by
      rw [Nat.cast_mul]
      exact hx.int_mul _
    have he : segment x (0 + ↑(n*p) : ℤ) p = segment x 0 p := by
      simp only [segment, zero_add]
      exact List.map_congr_left fun i _ => by rw [add_comm, h _]
    rw [Nat.succ_mul, segment_add, he, wordProd_append, ih, pow_succ']

theorem log_norm_repeat (hz : 0 < z) (ht : 1 / z ^ 2 ≤ 1 / 5)
    (hA : Realizes z A) (hx : Periodic x (p : ℤ)) :
    ∃ C : ℝ, ∀ n : ℕ,
      0 < ‖wordProd A (segment x 0 p) ^ n‖ ∧
      |Real.log ‖wordProd A (segment x 0 p) ^ n‖ -
        n * (27 * p * Real.log (phi z) - D (1 / z ^ 2) x p)| ≤ C := by
  obtain ⟨c,hc,h⟩ := hA
  refine ⟨Real.log c + 52, fun n => ?_⟩
  rw [← wordProd_repeat hx]
  let w := segment x 0 (n*p)
  have hB := B_pos hz ht w
  have hM := pos_of_mul_pos_right (hB.trans_le (h w).1) hc.le
  have hlo := Real.log_le_log hB (h w).1
  have hhi := Real.log_le_log hM (h w).2
  rw [Real.log_mul hc.ne' hM.ne'] at hlo
  rw [Real.log_mul hc.ne' hB.ne'] at hhi
  have hb := total_period x hz ht (n*p)
  rw [D_repeat hx, Nat.cast_mul, abs_le] at hb
  refine ⟨hM, abs_le.mpr ?_⟩
  dsimp only [w] at hlo hhi
  constructor <;> linarith only [hlo, hhi, hb]

theorem jsr_word (hz : 0 < z) (ht : 1 / z ^ 2 ≤ 1 / 5)
    (hA : Realizes z A) (hx : Periodic x (p : ℤ)) :
    jsr (fun _ : Bool => wordProd A (segment x 0 p)) =
      Real.exp (27 * p * Real.log (phi z) - D (1 / z ^ 2) x p) := by
  obtain ⟨C,h⟩ := log_norm_repeat hz ht hA hx
  let M := wordProd A (segment x 0 p)
  let a := 27 * p * Real.log (phi z) - D (1 / z ^ 2) x p
  have hl : Tendsto (fun n : ℕ => Real.log ‖M ^ n‖ * (1 / (n : ℝ))) atTop (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (g := fun n : ℕ => C / (n : ℝ))
      (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      rw [Real.norm_eq_abs, show Real.log ‖M ^ n‖ * (1 / (n : ℝ)) - a =
        (Real.log ‖M ^ n‖ - n*a) / n by field_simp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n)]
      exact div_le_div_of_nonneg_right (h n).2 (by positivity)
    · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact tendsto_nhds_unique (tendsto_const_jsr_matrix M) (hl.rexp.congr fun n =>
    (Real.rpow_def_of_pos (h n).1 _).symm)

/-- Equation (periodic) for any bounded-distortion realization.
The period need not be minimal. -/
theorem periodic_radius [Nonempty ι] (hz : 0 < z) (ht : 1 / z ^ 2 ≤ 1 / 5)
    (hA : Realizes z A) (hp : 0 < p) (hx : Periodic x (p : ℤ)) :
    1 / (p : ℝ) * Real.log (spectralRadius ℂ
      ((wordProd A (segment x 0 p)).map Complex.ofRealHom)).toReal =
      27 * Real.log (phi z) - D (1 / z ^ 2) x p / p := by
  rw [← jsr_const_real, jsr_word hz ht hA hx, Real.log_exp]
  field_simp

end Path

namespace Model

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem SimilarPair.jsr_word {A B : Bool → Matrix ι ι ℝ} (h : SimilarPair A B) (w : List Bool) :
    jsr (fun _ : Bool => wordProd A w) = jsr (fun _ : Bool => wordProd B w) := by
  obtain ⟨U,hu,he⟩ := h
  apply jsr_similar hu
  intro _
  induction w with
  | nil => simp
  | cons s w ih =>
    simp only [wordProd, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    rw [mul_assoc, he, ← mul_assoc, ih, mul_assoc]

theorem jsr_word_reindex (e : ι ≃ κ) (A : Bool → Matrix ι ι ℝ) (w : List Bool) :
    jsr (fun _ : Bool => wordProd (fun s => Matrix.reindex e e (A s)) w) =
      jsr (fun _ : Bool => wordProd A w) := by
  have he : wordProd (fun s => Matrix.reindex e e (A s)) w =
      Matrix.reindexAlgEquiv ℝ ℝ e (wordProd A w) := by
    rw [wordProd, wordProd, map_list_prod, List.map_reverse, List.map_map]
    rfl
  rw [he]
  exact jsr_reindex e (fun _ : Bool => wordProd A w)

set_option synthInstance.maxSize 512

theorem radius_P (c : ℕ) (w : List Bool) :
    rationalRadius ((intProd (evalPair P c) w).map (Int.castRingHom ℚ)) =
      jsr (fun _ : Bool => wordProd (canonical (196418 * (c : ℝ))) w) := by
  rw [← jsr_const_int (by decide : 0 < dim)]
  have he : asReal (fun _ => intProd (evalPair P c) w) =
      fun _ => wordProd (asReal (evalPair P c)) w := by
    funext b
    change (Int.castRingHom ℝ).mapMatrix (intProd (evalPair P c) w) = _
    rw [intProd, map_list_prod, List.map_reverse, List.map_map]
    rfl
  rw [he, funext (real_P c), jsr_word_reindex]
  exact (integral_similar c).jsr_word w

open JSR.Path

variable {z : ℝ} {x : ℤ → Bool} {p : ℕ}

/-- The canonical tensor product, using the Euclidean operator norm. -/
theorem periodic_radius (hz : 0 < z) (ht : 1 / z ^ 2 ≤ 1 / 5)
    (hp : 0 < p) (hx : Periodic x (p : ℤ)) :
    1 / (p : ℝ) * Real.log (spectralRadius ℂ
      ((wordProd (canonical z) (segment x 0 p)).map Complex.ofRealHom)).toReal =
      27 * Real.log (phi z) - D (1 / z ^ 2) x p / p :=
  Path.periodic_radius hz ht (canonical_realizes hz ht) hp hx

/-- Equation (periodic) after specialization of the integral polynomial pair. -/
theorem periodic_radius_P {c : ℕ} (hc : 0 < c) (hp : 0 < p) (hx : Periodic x (p : ℤ)) :
    1 / (p : ℝ) * Real.log (rationalRadius
      ((intProd (evalPair P c) (segment x 0 p)).map (Int.castRingHom ℚ))) =
      27 * Real.log (phi (196418 * (c : ℝ))) - D (1 / (196418 * (c : ℝ)) ^ 2) x p / p := by
  rw [radius_P, jsr_const_real]
  exact periodic_radius (by positivity) ((small_parameter hc).trans (by norm_num)) hp hx

end Model
end JSR
