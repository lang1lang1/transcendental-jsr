import JSR.OrbitTrace
import JSR.ShortPeriods

/-! # The three orbit products for the short gap cycle 244 -/

noncomputable section
namespace JSR.Gap.Orbit

open PowerSeries Matrix Finset Function

variable {R : Type*} [CommRing R]

def T₁ (t : R) := 1 + 4*t + 5*t^2 + 4*t^3 + 5*t^4

def T₂ (t : R) := 1 + t + t^2

theorem orbit_one (t : R) :
    (transfer word244 1 0 t 10).trace = T₁ t ∧
    (transfer word244 1 0 t 10).det = -t^10 := by
  norm_num [trace_fin_two, det_fin_two, transfer, word244, Matrix.mul_fin_two, T₁]
  constructor <;> ring

theorem orbit_two (t : R) {i : ℤ} (hi : i = 0 ∨ i = 1) :
    (transfer word244 2 i t 5).trace = T₂ t ∧
    (transfer word244 2 i t 5).det = -t^5 := by
  rcases hi with rfl | rfl <;>
    norm_num [trace_fin_two, det_fin_two, transfer, word244, Matrix.mul_fin_two, T₂] <;>
    constructor <;> ring

end JSR.Gap.Orbit
