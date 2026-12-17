import JSR.Finiteness
import JSR.PaperProof

/-! # A counterexample to the finiteness property for nonnegative rational matrices -/

namespace JSR.Paper

/-- Negative answer to OP-00161. For the word `[A₁, …, Aₖ]` the product is `Aₖ ⋯ A₁`. -/
theorem op00161 :
    ∃ (d : ℕ), 0 < d ∧ ∃ (S : Finset (Matrix (Fin d) (Fin d) ℚ)) (h : S.Nonempty),
      (∀ A ∈ S, ∀ i j, 0 ≤ A i j) ∧
      ¬ ∃ w : List S, 0 < w.length ∧
        rationalRadius ((w.map Subtype.val).reverse.prod) ^ (1 / (w.length : ℝ)) =
          rationalJSR S h := by
  obtain ⟨P, _, hP⟩ := not_finiteness_of_path path
  obtain ⟨hpos, hfin⟩ := hP 1 Nat.one_pos
  refine ⟨dim, by decide, asRational (evalPair P 1), asRational_nonempty _, ?_, hfin⟩
  intro A hA i j
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hA
  change (0 : ℚ) ≤ (evalPair P 1 s i j : ℚ)
  exact_mod_cast (hpos s i j).le

end JSR.Paper
