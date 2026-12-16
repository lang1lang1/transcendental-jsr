import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A multiplicative form of Fekete's lemma, including the zero growth case. -/

open Filter Set
open scoped Topology

noncomputable section
namespace JSR

/-- The infimum is taken over strictly positive lengths. -/
def growth (a : ℕ → ℝ) : ℝ :=
  sInf ((fun n : ℕ => a n ^ (1 / (n : ℝ))) '' Ici 1)

theorem growth_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) : 0 ≤ growth a := by
  apply le_csInf ((nonempty_Ici (a := (1 : ℕ))).image _)
  rintro _ ⟨n, _, rfl⟩
  exact Real.rpow_nonneg (ha n) _

theorem growth_le {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {n : ℕ} (hn : 0 < n) :
    growth a ≤ a n ^ (1 / (n : ℝ)) := by
  unfold growth
  refine csInf_le ?_ ⟨n, hn, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨m, _, rfl⟩
  exact Real.rpow_nonneg (ha m) _

/-- No positivity assumption on the limit, and no lower bound on log growth. -/
theorem tendsto_growth {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hm : ∀ m n, a (m + n) ≤ a m * a n) :
    Tendsto (fun n : ℕ => a n ^ (1 / (n : ℝ))) atTop (𝓝 (growth a)) := by
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact hl.trans_le (growth_le ha hn)
  by_cases h : ∀ n, 0 < a n
  · have sub : Subadditive (fun n => Real.log (a n)) := by
      intro m n
      rw [← Real.log_mul (h m).ne' (h n).ne']
      exact Real.log_le_log (h _) (hm m n)
    have hu' := (growth_nonneg ha).trans_lt hu
    have root_lt (n : ℕ) : a n ^ (1 / (n : ℝ)) < u ↔
        Real.log (a n) / n < Real.log u := by
      rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos (h n) _) hu',
        Real.log_rpow (h n), mul_comm, mul_one_div]
    obtain ⟨_, ⟨n, hn, rfl⟩, hnu⟩ := exists_lt_of_csInf_lt
      ((nonempty_Ici (a := (1 : ℕ))).image _) (show growth a < u from hu)
    have hn' : 0 < n := hn
    exact (sub.eventually_div_lt_of_div_lt hn'.ne' ((root_lt n).1 hnu)).mono
      fun m hmu => (root_lt m).2 hmu
  · push Not at h
    obtain ⟨k, hk⟩ := h
    filter_upwards [eventually_ge_atTop k, eventually_gt_atTop 0] with n hn hn'
    have hzero : a n = 0 := by
      apply le_antisymm _ (ha n)
      calc
        a n = a (k + (n - k)) := by rw [Nat.add_sub_of_le hn]
        _ ≤ a k * a (n - k) := hm _ _
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk (ha _)
    rw [hzero, Real.zero_rpow (by positivity : (1 : ℝ) / n ≠ 0)]
    exact (growth_nonneg ha).trans_lt hu

end JSR
