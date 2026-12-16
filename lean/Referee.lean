import JSR

/-! # Independent statement and axiom checks for the path theorem and MF-10

Run from the project directory with `lake env lean lean/Referee.lean`.
The types of `Referee.path` and `Referee.negative` use only Lean and Mathlib vocabulary. -/

set_option autoImplicit false

open Filter Finset Polynomial
open scoped Topology

namespace Referee

variable {d : ℕ} {α : Type}

/-- Read from left to right, applying the new letter after the previous ones. -/
private theorem accumulate (A : α → Matrix (Fin d) (Fin d) ℝ) (w : List α)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    w.foldl (fun B a => A a * B) M = JSR.wordProd A w * M := by
  induction w generalizing M with
  | nil => simp
  | cons a w ih =>
    rw [List.foldl_cons, ih]
    simp [JSR.wordProd, mul_assoc]

/-- The norm is that of a continuous linear map on Euclidean space.
The maximum is over all words, with repetitions allowed. -/
theorem limit_iff [Fintype α] [Nonempty α] (A : α → Matrix (Fin d) (Fin d) ℝ) (r : ℝ) :
    Tendsto (fun n : ℕ => univ.sup' univ_nonempty (fun w : Fin n → α =>
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        ((List.ofFn w).foldl (fun B a => A a * B) 1)‖ ^ (1 / (n : ℝ))))
      atTop (𝓝 r) ↔ JSR.jsr A = r := by
  simp_rw [accumulate, mul_one, ← JSR.wordProd_opNorm]
  exact ⟨fun h => tendsto_nhds_unique (JSR.tendsto_max_root A) h,
    fun h => h ▸ JSR.tendsto_max_root A⟩

open scoped Matrix.Norms.L2Operator in
/-- MF-10 also allows the rational matrices to act on complex Euclidean space.
Use the complex matrix norm restricted to the real image. -/
theorem complex_limit (S : Finset (Matrix (Fin d) (Fin d) ℚ)) (h : S.Nonempty) :
    letI : Nonempty S := h.to_subtype
    Tendsto (fun n : ℕ => univ.sup' univ_nonempty (fun w : Fin n → S =>
      ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
        ((List.ofFn w).foldl (fun B a => a.val.map (fun q : ℚ => (q : ℂ)) * B) 1)‖ ^
          (1 / (n : ℝ)))) atTop (𝓝 (JSR.rationalJSR S h)) := by
  let : Nonempty S := h.to_subtype
  let A := fun a : S => a.val.map (fun q : ℚ => (q : ℝ))
  let F : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ :=
    Complex.ofRealCLM.toLinearMap.mapMatrix
  have hi : Function.Injective F := by
    intro M N he
    ext i j
    exact Complex.ofReal_injective (congrArg (fun B => B i j) he)
  let e := LinearEquiv.ofInjective F hi
  have hw (w : List S) (M : Matrix (Fin d) (Fin d) ℝ) :
      w.foldl (fun B a => a.val.map (fun q : ℚ => (q : ℂ)) * B)
          (Complex.ofRealHom.mapMatrix M) =
        Complex.ofRealHom.mapMatrix (w.foldl (fun B a => A a * B) M) := by
    induction w generalizing M with
    | nil => rfl
    | cons a w ih =>
      have ha : a.val.map (fun q : ℚ => (q : ℂ)) = Complex.ofRealHom.mapMatrix (A a) := by
        ext i j
        simp [A]
      rw [List.foldl_cons, List.foldl_cons, ha, ← map_mul, ih]
  apply (JSR.tendsto_max_root_equiv A e).congr
  intro n
  refine Finset.sup'_congr univ_nonempty rfl fun w _ => ?_
  have he := hw (List.ofFn w) 1
  rw [map_one, accumulate, mul_one] at he
  rw [he]
  rfl

/-- A single pair works for all positive inputs. Both limits are written out. -/
theorem path :
    ∃ P : Bool → Matrix (Fin 2239488) (Fin 2239488) ℤ[X],
      (∀ a, (P a).det = 1) ∧ ∀ c : ℕ, 0 < c →
      (∀ a i j, 0 < Polynomial.eval (c : ℤ) (P a i j)) ∧
      (∀ a, ((P a).map (Polynomial.eval (c : ℤ))).det = 1) ∧
      ∃ s : ℝ, Tendsto (fun k : ℕ =>
        (((fun x : ℝ => x ^ 3 + x)^[k]) (196418 * (c : ℝ))) ^ (1 / (3 : ℝ) ^ k))
        atTop (𝓝 s) ∧
      Tendsto (fun n : ℕ => univ.sup' univ_nonempty (fun w : Fin n → Bool =>
        ‖Matrix.toEuclideanCLM (n := Fin 2239488) (𝕜 := ℝ)
          ((List.ofFn w).foldl (fun B a =>
            ((P a).map (fun p => ((Polynomial.eval (c : ℤ) p : ℤ) : ℝ))) * B) 1)‖ ^
              (1 / (n : ℝ)))) atTop (𝓝 (s ^ 27)) ∧
      Transcendental ℚ (s ^ 27) := by
  refine ⟨JSR.Model.P, JSR.Model.det_P, fun c hc =>
    ⟨JSR.Model.pos_P hc, JSR.det_evalPair _ JSR.Model.det_P c,
      JSR.phi (196418 * (c : ℝ)), JSR.tendsto_cubic_roots (by positivity),
      ?_, JSR.target_transcendental hc⟩⟩
  exact (limit_iff (JSR.asReal (JSR.evalPair JSR.Model.P c)) _).mpr (JSR.Model.formula hc)

/-- The actual polynomial matrices give two distinct rational generators
at every positive input, including the specialization used below. -/
theorem card_two {c : ℕ} (hc : 0 < c) :
    (univ.image (fun a : Bool => (JSR.Model.P a).map
      (fun p => ((Polynomial.eval (c : ℤ) p : ℤ) : ℚ)))).card = 2 := by
  have ht : Transcendental ℚ (JSR.jsr (JSR.asReal (JSR.evalPair JSR.Model.P c))) := by
    rw [JSR.Model.formula hc]
    exact JSR.target_transcendental hc
  exact JSR.card_two (by decide) _ ht

/-- Negation of the integer-polynomial question in the max-of-roots formulation. -/
theorem negative :
    ¬ ∀ d : ℕ, 0 < d →
      ∀ (S : Finset (Matrix (Fin d) (Fin d) ℚ)) (h : S.Nonempty),
        letI : Nonempty S := h.to_subtype
        ∀ r : ℝ, Tendsto (fun n : ℕ => univ.sup' univ_nonempty (fun w : Fin n → S =>
          ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
            ((List.ofFn w).foldl (fun B a => a.val.map (fun q : ℚ => (q : ℝ)) * B) 1)‖ ^
              (1 / (n : ℝ)))) atTop (𝓝 r) →
          ∃ p : ℤ[X], p ≠ 0 ∧ aeval r p = 0 := by
  intro h
  let A := JSR.evalPair JSR.Model.P 1
  let S := JSR.asRational A
  have hs : S.Nonempty := JSR.asRational_nonempty A
  let : Nonempty S := hs.to_subtype
  have he : JSR.rationalJSR S hs = JSR.targetValue 1 :=
    (JSR.rationalJSR_asRational A).trans (JSR.Model.formula Nat.one_pos)
  apply (JSR.transcendental_iff_no_int_root _).mp (JSR.target_transcendental Nat.one_pos)
  exact h 2239488 (by decide) S hs _ ((limit_iff
    (fun a : S => a.val.map (fun q : ℚ => (q : ℝ))) _).mpr he)

section Coefficients

open JSR.Gap FormalMultilinearSeries
open scoped NNReal ENNReal Classical

private theorem power_unique (b : ℕ → ℝ)
    (h : ∀ t : ℝ, 0 < t → t < 1 / 5 → HasSum (fun n => b n * t ^ n) 0) :
    b = 0 := by
  let p := ofScalars ℝ b
  have hp : 0 < p.radius := by
    let r : ℝ≥0 := 1 / 10
    have hr : 0 < (r : ℝ) := by norm_num [r]
    have hs := (h r hr (by norm_num [r])).summable.norm
    refine lt_of_lt_of_le (show (0 : ℝ≥0∞) < r by unfold r; positivity)
      (p.le_radius_of_summable_norm ?_)
    simpa only [p, ofScalars_norm, norm_mul, norm_pow, Real.norm_eq_abs,
      abs_of_pos hr] using hs
  have hs := (p.hasFPowerSeriesOnBall hp).hasFPowerSeriesAt
  have he : p = 0 := by
    by_contra hn
    have hi : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono _ fun x hx => ne_of_gt hx
    have hz : ∀ᶠ t : ℝ in 𝓝[>] 0, p.sum t = 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5))] with t ht ht'
      change ofScalarsSum b t = 0
      rw [ofScalars_sum_eq]
      exact (h t ht ht').tsum_eq
    exact hz.frequently ((hs.locally_ne_zero hn).filter_mono hi)
  funext n
  rw [← coeff_ofScalars (p := b), show ofScalars ℝ b = 0 from he]
  rfl

/-- Identify all coefficients using only the values of the real deficit on
the positive interval. This holds for any block, including an edge period. -/
theorem coefficients (x : ℤ → Bool) (p : ℕ) (a : ℕ → ℝ) :
    (∀ t : ℝ, 0 < t → t < 1 / 5 →
      HasSum (fun n => a n * t ^ n) (JSR.Path.D t x p)) ↔
    a = fun n => (S x p n : ℝ) := by
  have hs (t : ℝ) (ht : 0 < t) (ht' : t < 1 / 5) :
      HasSum (fun n => (S x p n : ℝ) * t ^ n) (JSR.Path.D t x p) := by
    simpa only [S, block, Rat.cast_sum, Finset.sum_mul, JSR.Path.D, JSR.Majorant.a]
      using hasSum_sum (fun i (_ : i ∈ range p) => hasSum_localSeries x i ht.le ht')
  refine ⟨fun ha => sub_eq_zero.mp (power_unique _ ?_), fun he => he.symm ▸ hs⟩
  intro t ht ht'
  simpa only [Pi.sub_apply, sub_mul, sub_self] using (ha t ht ht').sub (hs t ht ht')

/-- The first five coefficients of any expansion, with each implication
requiring exactly the vanishing of the preceding coefficients. -/
theorem low {x : ℤ → Bool} {p : ℕ} (hp : 0 < p)
    (hx : Function.Periodic (pair x 1) (p : ℤ)) (a : ℕ → ℝ)
    (ha : ∀ t : ℝ, 0 < t → t < 1 / 5 →
      HasSum (fun n => a n * t ^ n) (JSR.Path.D t x p)) :
    let N := fun w : List ℤ => (((range p).filter (fun i : ℕ => Occurs x w i)).card : ℝ)
    a 1 = 4 * ((range p).filter (fun i : ℕ => Triple x 1 i)).card ∧
    (a 1 = 0 → a 2 = 4 * ((range p).filter (fun i : ℕ => Alternating x i)).card ∧
    (a 2 = 0 → a 3 = 4 * (N [2,2] - N [2,2,2] + N [3,3]) ∧
    (a 3 = 0 → a 4 = 8 * N [2,2] + 4 * N [2,3,2] ∧
    (a 4 = 0 → a 5 = 4 * (N [4,3,4] + N [3,4,4] + N [4,4,3] + 2 * N [4,4,4]))))) := by
  rw [(coefficients x p a).mp ha]
  dsimp only
  constructor
  · have h := S_one_count hx
    rw [count_card] at h
    exact_mod_cast h
  intro h1
  norm_cast at h1
  constructor
  · have h := S_two_alternating hp hx h1
    rw [count_card] at h
    exact_mod_cast h
  intro h2
  norm_cast at h2
  have hs := separated hp hx ⟨h1,h2⟩
  constructor
  · have h := S_three hp hx h1 h2
    simp only [gapCount_spec hs, count_card] at h
    exact_mod_cast h
  intro h3
  norm_cast at h3
  constructor
  · have h := S_four hp hx h1 h2 h3
    simp only [gapCount_spec hs, count_card] at h
    exact_mod_cast h
  intro h4
  norm_cast at h4
  have h := S_five hp hx h1 h2 h3 h4
  simp only [gapCount_spec hs, count_card] at h
  exact_mod_cast h

/-- Read the two high coefficients directly from the analytic expansion.
Occurrences count exact consecutive gaps in the two-sided sequence. -/
theorem high {x : ℤ → Bool} {p : ℕ} (hp : 0 < p)
    (hx : Function.Periodic (pair x 1) (p : ℤ)) (a : ℕ → ℝ)
    (ha : ∀ t : ℝ, 0 < t → t < 1 / 5 →
      HasSum (fun n => a n * t ^ n) (JSR.Path.D t x p))
    (hz : ∀ n, 1 ≤ n → n ≤ 5 → a n = 0) :
    let N := fun w : List ℤ => (((range p).filter (fun i : ℕ => Occurs x w i)).card : ℝ)
    a 6 = 4 * (N [2,4,2,4] + N [4,2,4,2]) ∧ a 7 + 4 * a 6 = 8 * N [4,4] := by
  rw [(coefficients x p a).mp ha] at hz ⊢
  have hv (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 5) : S x p n = 0 := by
    exact_mod_cast (show (S x p n : ℝ) = 0 from hz n hn hn')
  have h1 := hv 1 le_rfl (by decide)
  have h2 := hv 2 (by decide) (by decide)
  have h := JSR.Gap.high hp hx h1 h2 (hv 3 (by decide) (by decide))
    (hv 4 (by decide) (by decide)) (hv 5 (by decide) le_rfl)
  simp only [gapCount_spec (separated hp hx ⟨h1,h2⟩), count_card] at h
  dsimp only
  exact_mod_cast h

end Coefficients

end Referee

#print axioms Referee.limit_iff
#print axioms Referee.complex_limit
#print axioms Referee.path
#print axioms Referee.card_two
#print axioms Referee.negative
#print axioms Referee.coefficients
#print axioms Referee.low
#print axioms Referee.high

set_option maxHeartbeats 8000000 in
open Lean in
-- Select by module of origin, including private declarations and auxiliary lemmas.
run_cmd do
  let header := (← getEnv).header
  let mut modules := #[]
  let mut generated : NameSet := {}
  let mut checked : Array ConstantInfo := #[]
  let mut total : Nat := 0
  let mut proofs : Nat := 0
  for mod in header.modules, data in header.moduleData do
    if (`JSR).isPrefixOf mod.module then
      modules := modules.push mod.module
      for c in data.constants do
        if c.isAxiom || c.isUnsafe then
          throwError "Unexpected declaration {c.name} in {mod.module}"
        if c.isPartial then
          -- Lean generates partial implementations for executable recursive definitions.
          let some original := Compiler.isUnsafeRecName? c.name |
            throwError "Unexpected partial declaration {c.name}"
          let safe ← getConstInfo original
          unless safe.isDefinition && !safe.isPartial && !safe.isUnsafe do
            throwError "Missing safe definition for {c.name}"
          generated := generated.insert c.name
        else
          checked := checked.push c
        for ax in ← collectAxioms c.name do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "Unexpected axiom {ax} in {c.name}"
        total := total + 1
        if c.isTheorem then proofs := proofs + 1
  let mut graph : NameMap (Array Name) := {}
  for c in checked do
    let mut deps : Array Name := #[]
    for e in c.type :: (c.value? true).toList do
      for dep in e.getUsedConstants do
        deps := deps.push dep
        if generated.contains dep then
          throwError "{c.name} references compiler implementation {dep}"
    graph := graph.insert c.name deps
  -- Check actual proof dependencies, independently of the module import graph.
  let shared := [`JSR.Gap.high_by_insertion, `JSR.Gap.high_without_double_four,
    `JSR.Gap.compress_cycle, `JSR.Gap.realize_gaps, `JSR.Gap.windows_change,
    `JSR.Gap.neighbor_left, `JSR.Gap.neighbor_right, `JSR.Gap.insert_four_direct, `JSR.Gap.insertion_constants,
    `JSR.Gap.coeff_word24_decimation, `JSR.Gap.coeff_word244_trace,
    `JSR.Gap.Orbit.characteristic, `JSR.Gap.Orbit.trace_formula,
    `JSR.Path.marked_closing, `JSR.Path.long_run_bound_from_marks,
    `JSR.Path.period_bound_from_marks]
  let ordered := [`JSR.Binary.Ordered.ordinary_factorization, `JSR.Binary.Ordered.det_words,
    `JSR.Binary.Ordered.det_roots, `JSR.Binary.Ordered.product_norm,
    `JSR.Binary.Ordered.two_translates, `JSR.Binary.Ordered.strict_periodic]
  for (root, extra) in [(`JSR.Paper.negative, [`JSR.Paper.path]),
      (`JSR.Binary.Ordered.exists_binary_pair, ordered)] do
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if seen.contains n then continue
      seen := seen.insert n
      if let some deps := graph.find? n then
        for dep in deps do
          if graph.contains dep then todo := dep :: todo
    for n in shared ++ extra do
      unless seen.contains n do throwError "{root} does not use {n}"
    for n in [`JSR.Gap.high, `JSR.Gap.high_counts, `JSR.Gap.four_gap_algebra,
        `JSR.Gap.insert_four, `JSR.Gap.coeff_word24, `JSR.Gap.coeff_word244,
        `JSR.Path.closing, `JSR.Path.finite_closing, `JSR.Path.period_bound,
        `JSR.Binary.Factors.words, `JSR.binary_pair] do
      if seen.contains n then throwError "{root} uses the alternative proof {n}"
    logInfo m!"Checked manuscript dependencies of {root}."
  logInfo m!"Compiler implementations outside logical proofs: {generated.toList.length}."
  for entry in ← ("lean/JSR" : System.FilePath).readDir do
    if entry.path.extension == some "lean" then
      let some stem := entry.path.fileStem | throwError "Missing module name"
      unless modules.contains (.str `JSR stem) do
        throwError "Missing import JSR.{stem}"
  logInfo m!"Checked {total} declarations ({proofs} theorems) from {modules.size} JSR modules."
