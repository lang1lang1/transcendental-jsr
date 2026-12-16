import JSR.Taylor
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Absolute majorants for the rational power series

We bound every finite sum of absolute coefficients at radius `1/5`. The
product inequality follows by embedding the coefficient triangle into
the square. This gives coefficient bounds before invoking convergence.
-/

noncomputable section
namespace JSR.Majorant

open Finset PowerSeries Filter Topology

abbrev Series := PowerSeries ℚ

def a (f : Series) (n : ℕ) : ℝ := ((coeff n f : ℚ) : ℝ)

def part (f : Series) (N : ℕ) : ℝ :=
  ∑ n ∈ range N, |a f n| * (1 / 5 : ℝ) ^ n

def Bound (f : Series) (b : ℝ) : Prop := ∀ N, part f N ≤ b

variable {f g : Series} {b c : ℝ}

lemma part_nonneg (f : Series) (N : ℕ) : 0 ≤ part f N :=
  sum_nonneg fun _ _ => by positivity

lemma Bound.nonneg (hf : Bound f b) : 0 ≤ b := (part_nonneg f 0).trans (hf 0)

lemma Bound.mono (hf : Bound f b) (h : b ≤ c) : Bound f c := fun N => (hf N).trans h

lemma Bound.coeff_le (hf : Bound f b) (n : ℕ) : |a f n| ≤ b * 5 ^ n := by
  have h := hf (n + 1)
  rw [part, sum_range_succ] at h
  have h' := (le_add_of_nonneg_left (part_nonneg f n)).trans h
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one] at h'
  exact (div_le_iff₀ (by positivity)).mp h'

lemma bound_zero : Bound 0 0 := by intro N; simp [part, a]

lemma bound_one : Bound 1 1 := by
  intro N
  cases N <;> simp [part, a, coeff_one, apply_ite, ite_mul]

lemma bound_X : Bound X (1 / 5) := by
  intro N
  simp [part, a, coeff_X, apply_ite, ite_mul]
  split <;> norm_num

lemma bound_C (q : ℚ) : Bound (PowerSeries.C q) |(q : ℝ)| := by
  intro N
  cases N <;> simp [part, a, coeff_C, apply_ite, ite_mul]

lemma part_add (f g : Series) (N : ℕ) :
    part (f + g) N ≤ part f N + part g N := by
  rw [part, part, part, ← sum_add_distrib]
  apply sum_le_sum
  intro n _
  rw [← add_mul]
  simp only [a, map_add, Rat.cast_add]
  exact mul_le_mul_of_nonneg_right (abs_add_le ..) (by positivity)

lemma Bound.add (hf : Bound f b) (hg : Bound g c) : Bound (f + g) (b + c) :=
  fun N => (part_add f g N).trans (add_le_add (hf N) (hg N))

lemma Bound.neg (hf : Bound f b) : Bound (-f) b := by
  intro N
  simpa [part, a] using hf N

lemma Bound.sub (hf : Bound f b) (hg : Bound g c) : Bound (f - g) (b + c) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma a_mul (f g : Series) (n : ℕ) :
    a (f * g) n = ∑ ij ∈ antidiagonal n, a f ij.1 * a g ij.2 := by
  simp [a, coeff_mul]

lemma part_mul (f g : Series) (N : ℕ) :
    part (f * g) N ≤ part f N * part g N := by
  let w (ij : ℕ × ℕ) := (|a f ij.1| * (1/5) ^ ij.1) * (|a g ij.2| * (1/5) ^ ij.2)
  have hd : (↑(range N) : Set ℕ).PairwiseDisjoint antidiagonal := by
    intro i _ k _ hik
    rw [Function.onFun, disjoint_left]
    intro p hp hp'
    exact hik ((mem_antidiagonal.mp hp).symm.trans (mem_antidiagonal.mp hp'))
  calc
    part (f * g) N ≤ ∑ n ∈ range N, ∑ ij ∈ antidiagonal n, w ij := by
      apply sum_le_sum
      intro n _
      rw [a_mul]
      refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)).trans ?_
      rw [sum_mul]
      apply le_of_eq
      refine sum_congr rfl fun p hp => ?_
      rw [abs_mul, ← mem_antidiagonal.mp hp, pow_add]
      unfold w
      ring
    _ ≤ ∑ ij ∈ range N ×ˢ range N, w ij := by
      rw [← sum_biUnion hd]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨n,hn,hp'⟩ := mem_biUnion.mp hp
        rw [mem_antidiagonal] at hp'
        rw [mem_range] at hn
        rw [mem_product, mem_range, mem_range]
        omega
      · intro p _ _; unfold w; positivity
    _ = part f N * part g N := by
      simp only [part, sum_product, w, sum_mul, mul_sum]
      rw [sum_comm]

lemma Bound.mul (hf : Bound f b) (hg : Bound g c) : Bound (f * g) (b * c) :=
  fun N => (part_mul f g N).trans (mul_le_mul (hf N) (hg N) (part_nonneg g _) hf.nonneg)

lemma Bound.pow (hf : Bound f b) (n : ℕ) : Bound (f ^ n) (b ^ n) := by
  induction n with
  | zero => simpa using bound_one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hf

lemma bound_sum {ι : Type*} {s : Finset ι} {F : ι → Series} {B : ι → ℝ}
    (h : ∀ i ∈ s, Bound (F i) (B i)) : Bound (∑ i ∈ s, F i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bound_zero
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun k hk => h k (mem_insert_of_mem hk))

lemma Bound.inv (hf : Bound (f - 1) b) (h₀ : constantCoeff f = 1) (hb : b < 1) :
    Bound f⁻¹ (1 / (1 - b)) := by
  intro N
  have h : f⁻¹ = 1 + (-(f - 1)) * f⁻¹ := by
    rw [neg_mul, sub_mul, PowerSeries.mul_inv_cancel _ (by simp [h₀]), one_mul]
    ring
  have h' := (part_add 1 (-(f - 1) * f⁻¹) N).trans (add_le_add (bound_one N)
    ((part_mul _ _ _).trans (mul_le_mul_of_nonneg_right (hf.neg N) (part_nonneg f⁻¹ N))))
  rw [← h] at h'
  rw [le_div_iff₀ (by linarith)]
  linarith

def Approx (F : ℕ → Series) (f : Series) : Prop :=
  ∀ n N : ℕ, n < N → coeff n (F N) = coeff n f

variable {F : ℕ → Series}

theorem Approx.bound (h : Approx F f) (hb : ∀ N, Bound (F N) b) : Bound f b := by
  intro N
  refine le_trans (le_of_eq ?_) (hb N N)
  refine sum_congr rfl fun n hn => ?_
  simp only [a, h n N (mem_range.mp hn)]

def polySub (f g : Series) (N : ℕ) :=
  ∑ i ∈ range N, PowerSeries.C (coeff i f) * g ^ i

theorem approx_polySub (hg : constantCoeff g = 0) (f : Series) :
    Approx (polySub f g) (f.subst g) := by
  intro n N hn
  rw [Gap.coeff_subst_range hg, polySub, map_sum]
  simp only [coeff_C_mul]
  symm
  refine sum_subset (range_mono hn) ?_
  intro i _ hi
  obtain ⟨r, hr⟩ := X_dvd_iff.mpr hg
  simp [hr, mul_pow, coeff_X_pow_mul', show ¬ i ≤ n by simp at hi; omega]

theorem bound_polySub (hg : Bound g c) (f : Series) (N : ℕ) :
    Bound (polySub f g N) (∑ i ∈ range N, |a f i| * c ^ i) :=
  bound_sum fun i _ => (bound_C _).mul (hg.pow i)

theorem Bound.subst (hf : Bound f b) (hg : Bound g (1 / 5)) (h₀ : constantCoeff g = 0) :
    Bound (f.subst g) b :=
  (approx_polySub h₀ f).bound fun N => (bound_polySub hg f N).mono (hf N)

lemma a_log (n : ℕ) : a (PowerSeries.log ℚ) (n + 1) = (-1 : ℝ) ^ n / (n + 1) := by
  simp [a, pow_add]

theorem bound_log_poly (hg : Bound g c) (hc : c < 1) (N : ℕ) :
    Bound (polySub (PowerSeries.log ℚ) g N) (c / (1-c)) := by
  apply (bound_polySub hg _ N).mono
  have h₀ := hg.nonneg
  cases N with
  | zero => simp; exact div_nonneg h₀ (by linarith)
  | succ N =>
    rw [sum_range_succ']
    simp only [a_log, show a (PowerSeries.log ℚ) 0 = 0 by simp [a], abs_zero, zero_mul,
      add_zero, abs_div, abs_pow, abs_neg, abs_one, one_pow]
    have hm := (hasSum_geometric_of_lt_one h₀ hc).mul_left c
    rw [← div_eq_mul_inv] at hm
    refine le_trans (sum_le_sum ?_) (hm.summable.sum_le_tsum (range N)
      (fun n _ => by positivity) |>.trans_eq hm.tsum_eq)
    intro i _
    rw [pow_succ', abs_of_pos (by positivity : (0 : ℝ) < i + 1)]
    exact mul_le_of_le_one_left (by positivity) ((div_le_iff₀ (by positivity)).mpr (by simp))

theorem Bound.logOf (hf : Bound (f - 1) b) (h₀ : constantCoeff f = 1) (hb : b < 1) :
    Bound (logOf f) (b / (1-b)) :=
  (approx_polySub (by simp [h₀] : constantCoeff (f - 1) = 0) _).bound
    (bound_log_poly hf hb)

end JSR.Majorant
