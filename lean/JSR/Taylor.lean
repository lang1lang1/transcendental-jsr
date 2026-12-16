import JSR.Periods
import JSR.Gaps

/-! # Taylor polynomial of the local deficit -/

noncomputable section
namespace JSR.Path

open Finset PowerSeries

def poly (t : ℝ) (x : ℤ → Bool) (i : ℤ) : ℝ :=
  ∑ n ∈ Icc 1 7, t ^ n * ((coeff n (Gap.localSeries x i) : ℚ) : ℝ)

def rem (t : ℝ) (x : ℤ → Bool) (i : ℤ) : ℝ := L t x i - poly t x i

end JSR.Path
