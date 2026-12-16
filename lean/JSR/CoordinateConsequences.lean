import JSR.Special
import JSR.Relations

/-!
# Orbit series and integer part of the target value

The orbit series on the complex exterior domain is the pullback of the
uniformly convergent series for `K`. Three steps of the real orbit give
both strict bounds and the precise integer part of the target value.
-/

noncomputable section
open Filter Topology
namespace JSR.Boettcher

variable {z : ℂ}

theorem tau_iterate_inv_sq (hz : 2 < ‖z‖) (j : ℕ) :
    tau^[j] (1 / z ^ 2) = 1 / (cubic^[j] z) ^ 2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, tau_inv_sq (phi_iterate hz j).1,
      Function.iterate_succ_apply']

def orbitTerm (j : ℕ) (z : ℂ) : ℂ :=
  Complex.log (1 + 1 / (cubic^[j] z) ^ 2) / 3 ^ (j+1)

theorem orbitTerm_eq (hz : 2 < ‖z‖) (j : ℕ) :
    orbitTerm j z = Kterm j (1 / z ^ 2) := by
  rw [orbitTerm, Kterm, tau_iterate_inv_sq hz, pow_succ, div_pow, one_pow]
  ring

theorem hasSum_orbit_log (hz : 2 < ‖z‖) (j : ℕ) :
    HasSum (fun m : ℕ => (-1 : ℂ) ^ (m+1) * (1 / (cubic^[j] z) ^ 2) ^ m / m)
      (Complex.log (1 + 1 / (cubic^[j] z) ^ 2)) :=
  Complex.hasSum_taylorSeries_log ((norm_inv_sq_lt (phi_iterate hz j).1).trans (by norm_num))

theorem hasSum_orbitTerm (hz : 2 < ‖z‖) :
    HasSum (fun j => orbitTerm j z) (K (1 / z ^ 2)) := by
  simp only [orbitTerm_eq hz]
  exact hasSum_K (norm_inv_sq_lt hz).le

theorem tendstoUniformlyOn_orbitTerm :
    TendstoUniformlyOn (fun s : Finset ℕ => fun z => ∑ j ∈ s, orbitTerm j z)
      (fun z => K (1 / z ^ 2)) atTop {z : ℂ | 2 < ‖z‖} := by
  have h := tendstoUniformlyOn_K.comp (fun z : ℂ => 1 / z ^ 2)
  refine (h.mono (fun z hz => (norm_inv_sq_lt hz).le)).congr (Eventually.of_forall ?_)
  intro s z hz
  exact Finset.sum_congr rfl fun j _ => (orbitTerm_eq hz j).symm

theorem phi_series (hz : 2 < ‖z‖) :
    phi z = z * Complex.exp (∑' j, Complex.log (1 + 1 / (cubic^[j] z) ^ 2) / 3 ^ (j+1)) := by
  rw [phi, ← (hasSum_orbitTerm hz).tsum_eq]
  rfl

end JSR.Boettcher

namespace JSR

variable {c : ℕ}

theorem targetValue_eq_phi_third (hc : 0 < c) :
    targetValue c = phi (cubic^[3] (196418 * (c : ℝ))) := by
  rw [phi_cubic_iterate (by positivity)]
  rfl

theorem targetValue_bounds (hc : 0 < c) :
    let y := cubic^[3] (196418 * (c : ℝ))
    (y ^ 3 + y) ^ (1 / 3 : ℝ) < targetValue c ∧
    targetValue c < Real.sqrt (y ^ 2 + 1) ∧
    0 < targetValue c - y ∧ targetValue c - y < 1 / (2 * y) := by
  intro y
  have hy : 0 < y := cubic_iterate_pos (by positivity) _
  rw [targetValue_eq_phi_third hc]
  refine ⟨?_, Real.lt_sqrt_of_sq_lt (phi_sq_lt hy), sub_pos.mpr (lt_phi hy), phi_sub_lt hy⟩
  have h := lt_phi (cubic_pos hy)
  rw [phi_cubic hy] at h
  have hh := Real.rpow_lt_rpow (cubic_pos hy).le h (by positivity : (0 : ℝ) < 1 / 3)
  rw [one_div, ← Nat.cast_ofNat (R := ℝ) (n := 3),
    Real.pow_rpow_inv_natCast (phi_pos hy).le (by decide : 3 ≠ 0)] at hh
  simpa only [Nat.cast_ofNat, one_div, cubic] using hh

theorem floor_targetValue (hc : 0 < c) :
    ⌊targetValue c⌋₊ = 196418 * Relations.T^[3] c := by
  have h : 0 < 196418 * Relations.T^[3] c := Nat.mul_pos (by decide) (Relations.iterate_pos hc _)
  rw [targetValue_eq_phi_third hc, ← Relations.scaled_iterate]
  simpa using floor_phi h

end JSR
