# Transcendental joint spectral radii and rational counterexamples to the finiteness conjecture

Lean 4 proves that a two-element set of rational matrices has a transcendental joint spectral radius. The matrices have strictly positive integer entries, order $2\,239\,488$ and determinant one. Their joint spectral radius is $\Phi(196418)^{27}$, where $\Phi$ is the normalized Böttcher coordinate of $x^3+x$.

The target is [OP-00163](https://clopen.solutions/OP-00163/) and [MF-10](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/matrix-functions-and-stability/MF-10). The construction and theorems correspond to [the core manuscript](../paper/core.tex).

## Where to start

[PaperProof.lean](JSR/PaperProof.lean) proves `JSR.Paper.path` and `JSR.Paper.negative` using the insertion proof and the extension of the interval between the outermost internal marks. [OrderedBinary.lean](JSR/OrderedBinary.lean) uses that same proof for the increasing-order binary construction. The original proofs remain available.

Read [`JSR.op00163_limit`](JSR/Statement.lean) for the two-element rational set, the maximum over all words of length $n$, its limit, and the exclusion of every nonzero integer polynomial. The same file states `JSR.polynomial_pair` for every positive integer input. [`JSR.negative`](JSR/Main.lean) directly negates the universal statement [`JSR.AlgebraicityQuestion`](JSR/Problem.lean).

| Result | Lean declaration |
| --- | --- |
| Joint spectral radius limit in the Euclidean operator norm | [`JSR.tendsto_max_root`](JSR/Radius.lean) |
| Explicit polynomial matrices, in lexicographic order | [`JSR.Model.P`](JSR/Construction.lean) |
| Degrees six and seven by compression and insertion | [`JSR.Gap.high_by_insertion`](JSR/HighByInsertion.lean) |
| Admissible extension on the exact marked interval | [`JSR.Path.marked_closing`](JSR/MarkedClosing.lean) |
| Quantitative bound, strict positivity and infimum zero | [`JSR.Paper.prop_path` and `JSR.Paper.infimum`](JSR/PaperProof.lean) |
| Transcendence at every positive rational argument | [`JSR.phi_transcendental`](JSR/Special.lean) |
| Exact joint spectral radius and the full path theorem | [`JSR.Paper.formula` and `JSR.Paper.path`](JSR/PaperProof.lean) |
| Failure of the finiteness property | [`JSR.no_finiteness`](JSR/ProductBound.lean) |
| Binary unimodular pair with eventual positivity | [`JSR.Binary.Ordered.exists_binary_pair`](JSR/OrderedBinary.lean) |
| Orbit class equations and infinite multiplicative independence | [`JSR.Relations.relations` and `JSR.Relations.infinite_independence`](JSR/Independence.lean) |

## Reproduction

Use Git and [Elan](https://github.com/leanprover/elan) or the exact Lean distribution specified in [lean-toolchain](../lean-toolchain). Run these commands from the repository root. The first build needs access to the public dependencies. With the pinned cache already installed, omit `lake exe cache get`. Lake reuses up-to-date modules.

```sh
lean --version
lake exe cache get
lake build
lake env lean lean/Audit.lean
lake env lean lean/Referee.lean
```

Lean and Mathlib use release `v4.35.0`. The [Lake manifest](../lake-manifest.json) pins Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679` and records the transitive revisions. Keep that manifest in place. The Lake library root is [JSR.lean](JSR.lean). The source and the pinned Lean dependencies suffice for the proofs.

[Audit.lean](Audit.lean) runs `#print axioms` on the endpoints and key intermediate theorems. The expected dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`. An axiom report concerns logical dependencies. Inspect the statement as well, especially the parameters of intermediate lemmas.

[Referee.lean](Referee.lean) checks statements in Lean and Mathlib vocabulary, the axiom dependencies of all project declarations and the proof dependencies of the manuscript endpoints. Run it from the repository root so the module coverage check sees `lean/JSR/`.

For a kernel replay of the entire import closure, including the imported Lean and Mathlib declarations, run

```sh
lake env leanchecker --fresh -v JSR
```

This starts with an empty kernel environment. It uses the current compiled modules and does not compile Mathlib from source. The target is the case-sensitive library name `JSR`.

For a focused review in a Lean file, use

```lean
import JSR

#print JSR.AlgebraicityQuestion
#print JSR.PathTheorem
#check JSR.op00163_limit
#check JSR.polynomial_pair
#print axioms JSR.Paper.negative
#print axioms JSR.Binary.Ordered.exists_binary_pair
#print axioms JSR.negative
#print axioms JSR.op00163_limit
#print axioms JSR.Relations.infinite_independence
```

The [proof map](FORMALIZATION.md) follows the paper section by section. Separate notes cover [the coordinate and special values](COORDINATES.md), [the binary lift](BINARY.md) and [multiplicative relations](RELATIONS.md). See the [verification record](../audit/replay.txt) and the [guide to the paper](../audit/README.md).
