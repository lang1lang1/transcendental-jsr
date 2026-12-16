import JSR.TensorNormBasis
import JSR.SharpNorm

/-!
# Euclidean norm estimate for the five path families

Dividing each orbit sum by the square root of its orbit size gives an
isometric embedding in the elementary tensor space. In these orthonormal
coordinates the operator norm is between B and 2^26 times B.
-/

noncomputable section
namespace JSR.Model

open Matrix JSR.Path
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

def tensorScales : Matrix Index Index ℝ :=
  diagonal fun i => Real.sqrt (tensorWeight i)

def tensorUnscales : Matrix Index Index ℝ :=
  diagonal fun i => (Real.sqrt (tensorWeight i))⁻¹

private theorem scales_mul : tensorScales * tensorUnscales = 1 := by
  rw [tensorScales, tensorUnscales, diagonal_mul_diagonal]
  simp only [mul_inv_cancel₀ (Real.sqrt_pos.mpr (tensorWeight_pos _)).ne', diagonal_one]

private theorem unscales_mul : tensorUnscales * tensorScales = 1 := by
  rw [tensorScales, tensorUnscales, diagonal_mul_diagonal]
  simp only [inv_mul_cancel₀ (Real.sqrt_pos.mpr (tensorWeight_pos _)).ne', diagonal_one]

/-- The normalized orbit sums in the elementary tensor basis. -/
def tensorBasis : Matrix AmbientIndex Index ℝ := orbitBasis * tensorUnscales

theorem tensorBasis_gram : tensorBasisᵀ * tensorBasis = 1 := by
  have hd : diagonal tensorWeight = tensorScales * tensorScales := by
    rw [tensorScales, diagonal_mul_diagonal]
    simp only [← sq, Real.sq_sqrt (tensorWeight_pos _).le]
  have hu : tensorUnscalesᵀ = tensorUnscales := diagonal_transpose _
  rw [tensorBasis, transpose_mul, hu, Matrix.mul_assoc, ← Matrix.mul_assoc orbitBasisᵀ,
    tensor_gram, hd, Matrix.mul_assoc tensorScales, scales_mul, Matrix.mul_one, unscales_mul]

private theorem norm_of_gram {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix κ ι ℝ) (hA : Aᵀ * A = 1) (v : EuclideanSpace ℝ ι) :
    ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h : (A *ᵥ v.ofLp) ⬝ᵥ (A *ᵥ v.ofLp) = v.ofLp ⬝ᵥ v.ofLp := by
    rw [← vecMul_transpose A v.ofLp, ← dotProduct_mulVec,
      vecMul_transpose, mulVec_mulVec, hA, one_mulVec]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [sq]
  exact h

/-- The Euclidean norm is the one induced from all elementary tensor coordinates. -/
theorem tensorBasis_isometry (v : EuclideanSpace ℝ Index) :
    ‖WithLp.toLp 2 (tensorBasis *ᵥ v.ofLp)‖ = ‖v‖ :=
  norm_of_gram _ tensorBasis_gram v

/-- Matrices of the tensor action in the normalized orbit-sum basis. -/
def orthonormalAction (z : ℝ) (s : Bool) : Matrix Index Index ℝ :=
  tensorScales * canonical z s * tensorUnscales

theorem orthonormalAction_wordProd (z : ℝ) (w : List Bool) :
    wordProd (orthonormalAction z) w =
      tensorScales * wordProd (canonical z) w * tensorUnscales := by
  induction w with
  | nil => simp [scales_mul]
  | cons s w ih =>
    simp only [wordProd, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    rw [ih, orthonormalAction, ← mul_assoc, ← mul_assoc, Matrix.mul_assoc _ tensorUnscales,
      unscales_mul, mul_one, Matrix.mul_assoc tensorScales]

theorem tensorBasis_intertwines (z : ℝ) (s : Bool) :
    ambient z s * tensorBasis = tensorBasis * orthonormalAction z s := by
  rw [tensorBasis, ← Matrix.mul_assoc, tensor_intertwines, orthonormalAction,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc orbitBasis tensorUnscales,
    unscales_mul, Matrix.mul_one]

theorem tensorBasis_word (z : ℝ) (w : List Bool) :
    wordProd (ambient z) w * tensorBasis = tensorBasis * wordProd (orthonormalAction z) w := by
  induction w with
  | nil => simp
  | cons s w ih =>
    simp only [wordProd, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    rw [Matrix.mul_assoc, tensorBasis_intertwines, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- Equation (tensornorm), including the endpoint and the empty word. -/
theorem tensor_norm {z : ℝ} (hz : 2 ≤ z) (w : List Bool) :
    Path.B z w ≤ ‖wordProd (orthonormalAction z) w‖ ∧
    ‖wordProd (orthonormalAction z) w‖ ≤ 2 ^ 26 * Path.B z w := by
  obtain ⟨he,hb⟩ := canonical_column hz w
  have h := weighted_norm _ _ tensorWeight_pos hb he
  rw [sum_tensorWeight] at h
  rw [orthonormalAction_wordProd]
  exact h

theorem orthonormalAction_jsr (z : ℝ) :
    jsr (orthonormalAction z) = jsr (canonical z) := by
  have hu : IsUnit tensorScales := ⟨⟨tensorScales, tensorUnscales, scales_mul, unscales_mul⟩, rfl⟩
  apply jsr_similar hu
  intro s
  rw [orthonormalAction, Matrix.mul_assoc _ tensorUnscales, unscales_mul, Matrix.mul_one]

theorem orthonormalAction_realizes {z : ℝ} (hz : 2 ≤ z) :
    Path.Realizes z (orthonormalAction z) := by
  refine ⟨2 ^ 26, by norm_num, fun w => ?_⟩
  obtain ⟨h,h'⟩ := tensor_norm hz w
  exact ⟨h.trans (le_mul_of_one_le_left (norm_nonneg _) (by norm_num)), h'⟩

end JSR.Model
