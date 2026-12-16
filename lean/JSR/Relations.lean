import JSR.Problem

/-! # The integer dynamical system associated with the cubic -/

namespace JSR.Relations

open Function

/-- Dynamics in the integer parameter, with the origin fixed. -/
def T (c : ℕ) : ℕ := c * (1 + 196418 ^ 2 * c ^ 2)

def Meet (a b : ℕ) : Prop := ∃ m n : ℕ, T^[m] a = T^[n] b

def PairSeparation : Prop :=
  ∀ a b m n : ℕ, 0 < a → 0 < b → 0 < m → 0 < n →
    targetValue a ^ m = targetValue b ^ n → Meet a b

theorem scaled_T (c : ℕ) :
    196418 * (T c : ℝ) = cubic (196418 * (c : ℝ)) := by
  unfold T cubic
  push_cast
  ring

theorem scaled_iterate (c n : ℕ) :
    196418 * (T^[n] c : ℝ) = cubic^[n] (196418 * (c : ℝ)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', scaled_T, ih, iterate_succ_apply']

theorem target_pos {c : ℕ} (hc : 0 < c) : 0 < targetValue c :=
  pow_pos (phi_pos (by positivity)) _

theorem target_T {c : ℕ} (hc : 0 < c) : targetValue (T c) = targetValue c ^ 3 := by
  rw [targetValue, targetValue, scaled_T, phi_cubic (by positivity), ← pow_mul, ← pow_mul]

theorem target_iterate {c : ℕ} (hc : 0 < c) (n : ℕ) :
    targetValue (T^[n] c) = targetValue c ^ (3 ^ n) := by
  rw [targetValue, targetValue, scaled_iterate, phi_cubic_iterate (by positivity),
    ← pow_mul, ← pow_mul, Nat.mul_comm]

theorem T_mono : StrictMono T := by
  intro a b h
  rw [T, T]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (by positivity))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left h.le _)) _))

theorem lt_T {c : ℕ} (hc : 0 < c) : c < T c := by
  rw [T, mul_add, mul_one]
  exact Nat.lt_add_of_pos_right (by positivity)

theorem le_iterate (c n : ℕ) : c ≤ T^[n] c := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    by_cases hc : c = 0
    · exact hc ▸ Nat.zero_le _
    · exact ih.trans (lt_T (lt_of_lt_of_le (Nat.pos_of_ne_zero hc) ih)).le

theorem iterate_pos {c : ℕ} (hc : 0 < c) (n : ℕ) : 0 < T^[n] c :=
  hc.trans_le (le_iterate c n)

theorem iterate_strictMono {c : ℕ} (hc : 0 < c) :
    StrictMono (fun n : ℕ => T^[n] c) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [iterate_succ_apply']
  exact lt_T (iterate_pos hc n)

variable {a b c : ℕ}

theorem Meet.refl (a : ℕ) : Meet a a := ⟨0, 0, rfl⟩

theorem Meet.symm (h : Meet a b) : Meet b a := by
  obtain ⟨m, n, he⟩ := h
  exact ⟨n, m, he.symm⟩

theorem Meet.trans (h : Meet a b) (h' : Meet b c) : Meet a c := by
  obtain ⟨i, j, hij⟩ := h
  obtain ⟨k, l, hkl⟩ := h'
  refine ⟨k + i, j + l, ?_⟩
  rw [iterate_add_apply, hij, ← iterate_add_apply, Nat.add_comm k j, iterate_add_apply,
    hkl, ← iterate_add_apply]

theorem Meet.comparable (h : Meet a b) : (∃ n, T^[n] a = b) ∨ (∃ n, T^[n] b = a) := by
  obtain ⟨m,n,he⟩ := h
  rcases le_total n m with hnm | hmn
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [iterate_add_apply] at he
    exact .inl ⟨k, T_mono.injective.iterate n he⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [iterate_add_apply] at he
    exact .inr ⟨k, T_mono.injective.iterate m he.symm⟩

theorem Meet.iterate_of_le (h : Meet a b) (hab : a ≤ b) : ∃ n, T^[n] a = b := by
  rcases h.comparable with h | ⟨k, hk⟩
  · exact h
  · exact ⟨0, hab.antisymm (hk ▸ le_iterate b k)⟩

theorem T_mod_five (c : ℕ) : T c % 5 ≠ 2 := by
  rw [T, Nat.mul_mod, Nat.add_mod 1, Nat.mul_mod (196418 ^ 2), Nat.pow_mod c]
  have h : c % 5 < 5 := Nat.mod_lt _ (by decide)
  generalize c % 5 = r at h ⊢
  interval_cases r <;> decide

theorem mod_five_distinct (ha : a % 5 = 2) (hb : b % 5 = 2) (h : Meet a b) : a = b := by
  rcases h.comparable with ⟨k, h⟩ | ⟨k, h⟩
  · cases k with
    | zero => exact h
    | succ k =>
      rw [iterate_succ_apply'] at h
      exact (T_mod_five (T^[k] a) (h ▸ hb)).elim
  · cases k with
    | zero => exact h.symm
    | succ k =>
      rw [iterate_succ_apply'] at h
      exact (T_mod_five (T^[k] b) (h ▸ ha)).elim

end JSR.Relations
