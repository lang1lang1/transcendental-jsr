# From the paper to Lean

[Paper (PDF)](../paper/transcendental-jsr.pdf) · [LaTeX source](../paper/core.tex) · [Proof map](../lean/FORMALIZATION.md) · [Verification record](replay.txt)

## The question and the counterexample

[`AlgebraicityQuestion`](../lean/JSR/Problem.lean#L21) quantifies over every positive dimension and every nonempty finite set of rational matrices of that order. It asks whether a nonzero polynomial over $\mathbb Z$ vanishes at the joint spectral radius. [`Paper.negative`](../lean/JSR/PaperProof.lean#L44) proves the negation.

For a direct check of the limit, read [`op00163_limit`](../lean/JSR/Statement.lean#L69). At $c=1$ the rational set has exactly two members. For each length $n$, take the maximum of $\|A_n\cdots A_1\|_2^{1/n}$ over all words, allowing repetition. Here the norm is the Euclidean operator norm. These maxima converge to $\Phi(196418)^{27}$, and no nonzero integer polynomial vanishes at this limit. [`Referee.negative`](../lean/Referee.lean#L107) states the negative answer using only Lean and Mathlib definitions.

## Numbered statements

Declaration names in the table omit the prefix `JSR.`. The source labels are stable across changes in pagination.

| Paper | Lean declaration | What to check |
| --- | --- | --- |
| Theorem 1 [`thm:path`](../paper/core.tex) | [`Paper.path`](../lean/JSR/PaperProof.lean#L42), [`polynomial_pair`](../lean/JSR/Statement.lean#L54) | One pair of order $2\,239\,488$ works for every positive $c$. Its determinants are one in $\mathbb Z[X]$. The evaluations are strictly positive and have transcendental joint spectral radius $\Phi(196418c)^{27}$. |
| Lemma 2 [`lem:path-step`](../paper/paths.tex#L79) | [`Path.decimation`](../lean/JSR/Decimation.lean#L216) | Both signs and the exact substitution $t\mapsto t^3/(1+t)^2$ from period $3p$ to $p$. |
| Lemma 3 [`lem:low`](../paper/certificate.tex#L43) | [`Gap.S_three`](../lean/JSR/Marked.lean#L314), [`Gap.S_four`](../lean/JSR/Fourth.lean#L218), [`Gap.S_five`](../lean/JSR/Fifth.lean#L167) | Each identity assumes vanishing only through the preceding degree. |
| Lemma 4 [`lem:high`](../paper/certificate.tex#L96) | [`Gap.high_by_insertion`](../lean/JSR/HighByInsertion.lean#L119) | $S_6=4(N_{2424}+N_{4242})$ and $S_7+4S_6=8N_{44}$ for any positive edge period once the first five coefficients vanish. |
| Proposition 5 [`prop:path`](../paper/certificate.tex#L210) | [`Paper.prop_path`](../lean/JSR/PaperProof.lean#L24), [`Paper.infimum`](../lean/JSR/PaperProof.lean#L35) | Both quantitative bounds, strict positivity even at $\Delta=0$, and infimum zero for the period averages when $0<t\le 2^{-35}$. |
| Lemma 6 [`lem:special`](../paper/coordinates.tex#L9) | [`phi_transcendental`](../lean/JSR/Special.lean#L61) | The result for every positive rational argument includes all rational $z>2$. |
| Corollary 7 [`cor:binary`](../paper/binary_pair.tex#L4) | [`Binary.Ordered.exists_binary_pair`](../lean/JSR/OrderedBinary.lean#L118) | Both binary matrices have determinant one. The pair preserves the joint radius and every individual product radius. Normalized radii are strictly smaller for nonempty words. All products of length at least $\ell-1$ are strictly positive. |
| Theorem 8 [`thm:ind`](../paper/relations.tex#L8) | [`Relations.independent`](../lean/JSR/Independence.lean#L15), [`Relations.infinite_independence`](../lean/JSR/Independence.lean#L68) | Disjoint forward orbits imply independence modulo nonzero algebraic numbers, in particular for the family $c=5n+2$. |
| Corollary 9 [`cor:relations`](../paper/relations.tex#L59) | [`Relations.relations`](../lean/JSR/Independence.lean#L21) | Both directions of the weighted class equations, allowing repeated parameters and intersecting orbits. |

[`Model.P`](../lean/JSR/Construction.lean#L63) gives the polynomial matrices by indexed tensor products. [`no_finiteness`](../lean/JSR/ProductBound.lean#L125) proves that no nonempty product attains their joint spectral radius after normalization.

## Following the arguments

- **Insertion.** [`Referee.coefficients`](../lean/Referee.lean#L162) identifies the coefficients with those of any convergent expansion of the analytic deficit. [Compression](../lean/JSR/CompressCycle.lean#L92) removes one four from a double four. [Reinsertion](../lean/JSR/HighByInsertion.lean#L94) recovers the change in both high coefficients. The constants come from [decimating the cycle $24$](../lean/JSR/ShortDecimation.lean) and [computing the orbit traces for $244$](../lean/JSR/OrbitTraceProducts.lean). The [half-period identity](../lean/JSR/OrbitTrace244.lean#L86) accounts for the sign change after ten sites.
- **Extension.** [`Path.marked_closing`](../lean/JSR/MarkedClosing.lean#L117) preserves the entire interval $[m_0,m_{k-1}+1]$ between the outermost internal marked edges. Its period bound gives the long-run estimate $-21B$ used in [strong induction](../lean/JSR/MarkedInduction.lean#L27).
- **Binary matrices.** The [factor lists and prime](../lean/JSR/OrderedBinary.lean#L74) exist for each $c$. Once chosen, increasing column order and the forward shift determine [every entry](../lean/JSR/OrderedLift.lean#L49). The [position polynomial](../lean/JSR/OrderedWords.lean#L253) and [root-of-unity product](../lean/JSR/OrderedFourier.lean#L68) give the determinant. See the [binary construction](../lean/BINARY.md).

### Differences in proof

Lean obtains the path estimates by real contraction and absolute coefficient bounds. The paper uses Cauchy estimates. The formal norm estimates apply to the [specific tensor representation](../lean/JSR/TensorNorm.lean). The general symmetric-power norm identity is unnecessary for that argument. The [special-value proof](../lean/COORDINATES.md) covers the rational arguments in Lemma 6. For Theorem 8, Lean proves independence for this cubic by a [multivariate auxiliary polynomial](../lean/RELATIONS.md), while the paper invokes Xie's general theorem.

The library also contains a telescoping proof of Lemma 4, an extension using complete blocks and a diagonal-first binary construction. [`Referee.lean`](../lean/Referee.lean) checks the actual dependencies of `JSR.Paper.negative` and `JSR.Binary.Ordered.exists_binary_pair` to distinguish the arguments above from these alternatives.

## Verification target for OP-00163

The [submission manifest](../preprint.toml) identifies the claim as a disproof. The Lake target `JSR` imports [`JSR.Paper.negative`](../lean/JSR/PaperProof.lean#L44), whose type is `¬ JSR.AlgebraicityQuestion`. The repository root contains the Lake configuration and the manifest. The source directory is `lean/`.

## Reproduce the checks

With Git and [Elan](https://github.com/leanprover/elan) installed, run from the repository root. Keep the [toolchain](../lean-toolchain) and [dependency manifest](../lake-manifest.json) pinned.

```sh
lake exe cache get
lake build
lake env lean lean/Audit.lean
lake env lean lean/Referee.lean
lake env leanchecker --fresh -v JSR
```

[`Audit.lean`](../lean/Audit.lean) reports the axioms of selected declarations. `Referee.lean` also checks every project module for axiom dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The final command replays the logical declarations in the import closure of [`JSR`](../lean/JSR.lean) in an empty kernel environment using the pinned Lean kernel. The two audit clients run separately. The mathematical correspondence between the Lean statements and the prose remains a matter for the reader.
