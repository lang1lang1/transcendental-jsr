import JSR.MultiHeightRates
import JSR.MultiJet

/-!
# From a minimal dependence to independence of disjoint orbits

The auxiliary coordinate has a geometric sequence of values in one number
field. All other coordinates follow the cubic and have free jets. Two
coordinates with exponents of the same sign cannot both be auxiliary.
-/

noncomputable section
open Finset NumberField IntermediateField
open scoped Classical

namespace JSR.Multi

variable {I : Type} {c : I → ℕ} {ω : ℝ}

theorem rigid_points (hc : ∀ i, 0 < c i) (ha : IsAlgebraic ℚ ω)
    (s : Finset (Option I)) : Rigid (fun i : s => point c ω i) := by
  let K := ℚ⟮ω⟯
  let : FiniteDimensional ℚ K := adjoin.finiteDimensional ha.isIntegral
  let : NumberField K := NumberField.of_module_finite ℚ K
  let w : K := ⟨ω, mem_adjoin_simple_self ℚ _⟩
  let σ : K →+* ℂ := Complex.ofRealHom.comp K.val.toRingHom
  apply rigid_of_projective σ
  intro i
  cases h : i.val with
  | none =>
    have hh := projective_geometric σ w⁻¹
    simp only [map_inv₀, show σ w = (ω : ℂ) from rfl] at hh
    exact hh
  | some j =>
    have hh := projective_cubic σ (z := 196418 * (c j : ℚ)) (by have := hc j; positivity)
    push_cast at hh
    simpa only [← Relations.scaled_iterate, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast] using! hh

def pointCoeff : Option I → ℕ → ℕ → ℚ
  | none => diagonal
  | some _ => coeff

theorem jet_points (hc : ∀ i, 0 < c i) (hω : 1 < ω) (i : Option I) :
    Jet (rate c ω i) (point c ω i) (pointCoeff i) := by
  cases i with
  | none => exact geometric_jet hω
  | some j =>
    have hh := iterate_jet (show 0 < 196418 * (c j : ℝ) by have := hc j; positivity)
    simpa only [← Relations.scaled_iterate, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast] using! hh

theorem independence (h : Impossible) (hs : Relations.PairSeparation) :
    Relations.Independence := by
  intro I inst c hc hsep e hprod j
  by_contra hj
  obtain ⟨ω,hω,ha,k,hk⟩ := log_aux (Relations.product_pos hc e) hprod
  have he : ∃ i, coefficient e k i ≠ 0 := ⟨some j, by simp [coefficient, hj]⟩
  obtain ⟨s,hsn,r,hr⟩ := minimal_dependence (rate_pos hc hω) (rate_relation hc e k hk) he
  let : Nonempty s := hsn.to_subtype
  have hinc : Incommensurable (fun i : s => rate c ω i) := fun a b hab =>
    rate_incommensurable hs hc hsep hω ha _ _ (mt Subtype.ext hab)
  obtain ⟨a,b,hab,hsign⟩ := same_sign hinc hr
  have hh (u v : s) (hne : u ≠ v) (huv : 0 < r u * r v) (i : I)
      (hi : v.val = some i) : False := by
    apply h _ r _ (fun i : s => pointCoeff i.val) v hr ⟨u,hne,huv⟩
      (rigid_points hc ha s) (fun i => jet_points hc hω i.val)
    rw [hi]
    exact free_coeff
  cases hb : b.val with
  | some i => exact hh a b hab hsign i hb
  | none =>
    cases ha : a.val with
    | some i => exact hh b a hab.symm (by rw [mul_comm]; exact hsign) i ha
    | none => exact hab (Subtype.ext (ha.trans hb.symm))

end JSR.Multi
