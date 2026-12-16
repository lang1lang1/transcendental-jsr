import JSR.High
import JSR.Fifth

/-!
# Contributions of the first selected mark

Expand each sampled sign pair into unit edges. Selecting the first marked
edge of a product leaves a product on the remaining edge offsets. Its
coefficient depends only on the differences from that first offset.
-/

namespace JSR.Gap

open Function

def offsets (j : ℕ) (w : List ℤ) : List ℤ :=
  w.flatMap (fun a => (List.range j).map (fun k : ℕ => (j : ℤ) * a + k))

noncomputable def edgeProd (x : Seq) (w : List ℤ) (i : ℤ) : ℚ :=
  (w.map fun a => pair x 1 (i + a)).prod

variable {x : Seq} {p : ℕ}

lemma edgeProd_cons (x : Seq) (a : ℤ) (w : List ℤ) (i : ℤ) :
    edgeProd x (a :: w) i = pair x 1 (i + a) * edgeProd x w i := by simp [edgeProd]

lemma periodic_edgeProd (hx : Periodic (pair x 1) (p : ℤ)) (w : List ℤ) :
    Periodic (edgeProd x w) (p : ℤ) := by
  induction w with
  | nil => intro; rfl
  | cons a w ih =>
    intro i
    simp only [edgeProd_cons, hx.add_const a i, ih i]

lemma unit_edges (x : Seq) (i a : ℤ) (j : ℕ) :
    edgeProd x ((List.range j).map fun k : ℕ => a + k) i = pair x j (i + a) := by
  induction j with
  | zero => simp [edgeProd, pair]
  | succ j ih =>
    unfold edgeProd at ih ⊢
    rw [List.range_succ, List.map_append, List.map_append, List.prod_append, ih]
    simp only [List.map_singleton, List.prod_singleton, Nat.cast_succ, ← add_assoc, pair_chain]

lemma sample_eq (x : Seq) (j : ℕ) (w : List ℤ) :
    sample x j w = edgeProd x (offsets j w) := by
  funext i
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [sample, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, offsets, offsets, List.flatMap_cons]
    have he (a b : List ℤ) : edgeProd x (a ++ b) i = edgeProd x a i * edgeProd x b i := by
      simp [edgeProd]
    rw [he, unit_edges]

/-- Integer weights of unit edges, relative to a reference position. -/
def edges (x : Seq) (i r : ℤ) : ℤ :=
  if x (i + r) = x (i + r + 1) then 1 else -1

lemma edges_cast (x : Seq) (i r : ℤ) : (edges x i r : ℚ) = pair x 1 (i + r) := by
  unfold edges
  by_cases h : Mark x (i + r)
  · rw [ite_eq_left (show x (i + r) = x (i + r + 1) from h), (edge_one_iff ..).mpr h]
    simp
  · rw [ite_eq_right (show x (i + r) ≠ x (i + r + 1) from h), (sq_eq_one_iff.mp (pair_sq x 1 (i + r))).resolve_left
      (mt (edge_one_iff x _).mp h)]
    simp

/-- Weight of the support, after translating its first selected mark to zero. -/
def weight (d : ℤ) (e : ℤ → ℤ) : List ℤ → ℤ
  | [] => d
  | a :: w => 2 * (w.map fun b => e (b - a)).prod - weight d e w

lemma weight_cast (x : Seq) (i a : ℤ) (w : List ℤ) :
    (weight (step x i) (edges x i) (a :: w) : ℚ) =
      2 * edgeProd x w (i - a) - (weight (step x i) (edges x i) w : ℚ) := by
  rw [weight]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, edgeProd]
  have hc (l : List ℤ) : (l.prod : ℚ) = (l.map fun a : ℤ => (a : ℚ)).prod :=
    map_list_prod (Int.castRingHom ℚ) l
  rw [hc, List.map_map]
  congr 4
  funext b
  rw [Function.comp_apply, edges_cast, show i + (b - a) = i - a + b by ring]

theorem block_weight (hx : Periodic (pair x 1) (p : ℤ)) (h : Separated x) (w : List ℤ) :
    block p (edgeProd x w) = marked x p (fun i => (weight (step x i) (edges x i) w : ℚ)) := by
  induction w with
  | nil =>
      rw [show edgeProd x [] = fun _ => 1 from rfl, block_const, mul_one]
      exact (marked_step hx h).symm
  | cons a w ih =>
      rw [show edgeProd x (a :: w) = fun i => pair x 1 (i + a) * edgeProd x w i by
            funext i; exact edgeProd_cons ..,
          peel hx (periodic_edgeProd hx w) a, ih]
      simp_rw [weight_cast, marked_sub, marked_mul]

def contribution (d : ℤ) (e : ℤ → ℤ) (j : ℕ) (w : List ℤ) : ℤ :=
  weight d e (offsets j w)

theorem corr_weight (hx : Periodic (pair x 1) (p : ℤ)) (h : Separated x)
    (j : ℕ) (w : List ℤ) :
    corr x p j w =
      marked x p (fun i => (contribution (step x i) (edges x i) j w : ℚ)) := by
  rw [corr, sample_eq, block_weight hx h]
  rfl

/-- A support of diameter at most thirteen suffices for both high coefficients. -/
abbrev fits (w : List ℤ) := w.Pairwise (fun a b => 0 < b - a ∧ b - a ≤ 13)

theorem weight_local (d : ℤ) {e e' : ℤ → ℤ}
    (he : ∀ r : ℤ, 0 < r → r ≤ 13 → e r = e' r)
    (w : List ℤ) (hw : fits w) :
    weight d e w = weight d e' w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [fits, List.pairwise_cons] at hw
    rw [weight, weight, ih hw.2]
    have heq : w.map (fun b => e (b - a)) = w.map (fun b => e' (b - a)) := by
      apply List.map_congr_left
      intro b hb
      exact he _ (hw.1 b hb).1 (hw.1 b hb).2
    rw [heq]

end JSR.Gap
