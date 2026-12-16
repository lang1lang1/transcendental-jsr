import JSR.SeparationLimits
import JSR.Relations

/-!
# Separation of positive integer orbits

After absorbing powers of three into the orbit, equal powers of the
coordinate force equality of the first or second powers by comparison
of Laurent remainders. Since `⌊Φ(x)²⌋ = x²`, equality between the first
and second powers would force squaring to commute with the cubic at a
positive argument.
-/

noncomputable section
namespace JSR.Relations

private theorem floor_phi_sq {x : ℕ} (hx : 0 < x) : ⌊phi x ^ 2⌋₊ = x ^ 2 := by
  have h : 0 < (x : ℝ) := by positivity
  rw [Nat.floor_eq_iff (sq_nonneg _), Nat.cast_pow]
  exact ⟨pow_le_pow_left₀ h.le (lt_phi h).le _, phi_sq_lt h⟩

private theorem phi_sq_ne {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    phi x ^ 2 ≠ phi y := by
  intro h
  have he : x ^ 2 = y := by rw [← floor_phi_sq hx, h, floor_phi hy]
  subst y
  have ht : phi (cubicNat x) ^ 2 = phi (cubicNat (x ^ 2)) := by
    simp only [cubicNat, Nat.cast_add, Nat.cast_pow] at h ⊢
    change phi (cubic x) ^ 2 = phi (cubic ((x : ℝ) ^ 2))
    rw [phi_cubic (by positivity), phi_cubic (by positivity), ← h, ← pow_mul, ← pow_mul]
  have hc : (cubicNat x) ^ 2 = cubicNat (x ^ 2) := by
    rw [← floor_phi_sq (by unfold cubicNat; positivity), ht,
      floor_phi (by unfold cubicNat; positivity)]
  unfold cubicNat at hc
  nlinarith [show 0 < x ^ 4 by positivity]

private theorem eq_of_small_powers {x y e f : ℕ} (hx : 0 < x) (hy : 0 < y)
    (he : e = 1 ∨ e = 2) (hf : f = 1 ∨ f = 2)
    (h : phi x ^ e = phi y ^ f) : x = y := by
  have hinj (h' : phi x = phi y) : x = y := by rw [← floor_phi hx, h', floor_phi hy]
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl
  · exact hinj (by simpa using h)
  · exact (phi_sq_ne hy hx (by simpa using h.symm)).elim
  · exact (phi_sq_ne hx hy (by simpa using h)).elim
  · exact hinj ((pow_left_inj₀ (phi_pos (by positivity)).le
      (phi_pos (by positivity)).le (by decide : 2 ≠ 0)).mp h)

theorem eq_of_phi_pow_eq_of_three_not_dvd {x y a b : ℕ}
    (hx : 0 < x) (hy : 0 < y) (ha : ¬ 3 ∣ a) (hb : ¬ 3 ∣ b)
    (h : phi x ^ a = phi y ^ b) : x = y := by
  obtain ⟨P, r, u, hu, hr₀, hr, hp⟩ := laurent_orbit hx ha
  obtain ⟨Q, s, v, hv, hs₀, hs, hq⟩ := laurent_orbit hy hb
  have he := equal_rates (P := P) (Q := Q) (x := fun n => cubicNat^[n] x)
    (y := fun n => cubicNat^[n] y) (pow_pos (phi_pos (by positivity)) _)
    (pow_pos (phi_pos (by positivity)) _) hu hv hr₀ hs₀ hr hs
    (fun n => by rw [hp, hq, h])
  exact eq_of_small_powers hx hy (by split <;> simp) (by split <;> simp) he

private theorem absorb_three {x a : ℕ} (hx : 0 < x) (ha : 0 < a) :
    ∃ i m : ℕ, ¬ 3 ∣ m ∧ phi (cubicNat^[i] x) ^ m = phi x ^ a := by
  induction a using Nat.strong_induction_on generalizing x with
  | h a ih =>
    by_cases hd : 3 ∣ a
    · obtain ⟨m, rfl⟩ := hd
      obtain ⟨i, k, hk, he⟩ := ih m (by omega) (x := cubicNat x)
        (by unfold cubicNat; positivity) (by omega)
      refine ⟨i+1, k, hk, ?_⟩
      rw [Function.iterate_succ_apply, he, mul_comm, pow_mul', cubicNat]
      push_cast
      rw [← cubic, phi_cubic (by positivity)]
    · exact ⟨0, a, hd, rfl⟩

theorem cubicNat_iterate_pos {x : ℕ} (hx : 0 < x) (n : ℕ) : 0 < cubicNat^[n] x := by
  have h : 0 < (cubicNat^[n] x : ℝ) := by
    rw [cubicNat_cast]
    exact cubic_iterate_pos (by positivity) n
  exact_mod_cast h

/-- Two positive powers can agree only on intersecting forward orbits. -/
theorem meet_of_phi_pow_eq {x y a b : ℕ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b) (h : phi x ^ a = phi y ^ b) :
    ∃ i j : ℕ, cubicNat^[i] x = cubicNat^[j] y := by
  obtain ⟨i, m, hm, he⟩ := absorb_three hx ha
  obtain ⟨j, n, hn, hf⟩ := absorb_three hy hb
  exact ⟨i, j, eq_of_phi_pow_eq_of_three_not_dvd (cubicNat_iterate_pos hx i)
    (cubicNat_iterate_pos hy j) hm hn (he.trans (h.trans hf.symm))⟩

theorem pairSeparation : PairSeparation := by
  intro a b m n ha hb hm hn h
  unfold targetValue at h
  rw [← pow_mul, ← pow_mul] at h
  have he : phi (↑(196418 * a : ℕ)) ^ (27 * m) = phi (↑(196418 * b : ℕ)) ^ (27 * n) := by
    push_cast
    exact h
  obtain ⟨i, j, hij⟩ := meet_of_phi_pow_eq (by positivity) (by positivity)
    (by positivity) (by positivity) he
  have hc := congrArg (fun z : ℕ => (z : ℝ)) hij
  rw [cubicNat_cast, cubicNat_cast] at hc
  push_cast at hc
  rw [← scaled_iterate, ← scaled_iterate] at hc
  exact ⟨i, j, Nat.cast_injective (R := ℝ) (mul_left_cancel₀ (by norm_num) hc)⟩

end JSR.Relations
