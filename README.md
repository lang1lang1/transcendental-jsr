# Transcendental joint spectral radii and rational counterexamples to the finiteness conjecture

**Zecheng Li** · China University of Geosciences (Beijing) · [li_zecheng@email.cugb.edu.cn](mailto:li_zecheng@email.cugb.edu.cn)

**Preprint** · Zenodo v1.0 · 16 December 2026 · [DOI 10.5281/zenodo.25294710](https://doi.org/10.5281/zenodo.25294710) · [Verified Lean source at `538b452`](https://github.com/lang1lang1/transcendental-jsr/tree/538b4520862c3e87da1097e07142d91dfa40efb8/lean)

[Preprint (PDF)](paper/transcendental-jsr.pdf) · [LaTeX](paper/core.tex) · [中文导读](README.zh-CN.md) · [Paper to Lean](audit/README.md) · [Verification record](audit/replay.txt)

Must the joint spectral radius of a nonempty finite set of rational matrices be algebraic? Theorem 1 answers [OP-00163](https://clopen.solutions/OP-00163/) and [MF-10](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/matrix-functions-and-stability/MF-10) in the negative. Two strictly positive integer matrices of order $2\,239\,488$ and determinant one suffice.

The same pair of polynomial matrices works for every positive integer $c$. For $f(x)=x^3+x$ and $z>2$, the formula is

$$
\widehat\rho(P_+(c),P_-(c))=\Phi(196418c)^{27},
\qquad \Phi(z)=\lim_{k\to\infty}\left(f^{\circ k}(z)\right)^{1/3^k}.
$$

This value is transcendental. Every nonempty product $A_w$ of rational matrices has algebraic normalized spectral radius $\rho(A_w)^{1/|w|}$. Thus no finite product attains the joint spectral radius. The paper also gives binary matrices with the same joint spectral radius and determinant one, for which every sufficiently long product is strictly positive.

## Read or check the proof

| Question | Lean sources |
| --- | --- |
| What is the precise counterexample at $c=1$? | [The rational set and its norm limit](lean/JSR/Statement.lean) |
| How are the two polynomial matrices constructed? | [Tensor factors and basis](lean/JSR/Construction.lean) |
| How does the argument cover arbitrary periods? | [Insertion](lean/JSR/HighByInsertion.lean), [interval extension](lean/JSR/MarkedClosing.lean) and [the main theorem](lean/JSR/PaperProof.lean) |
| Why is the value transcendental? | [Rational special values](lean/JSR/Special.lean) |
| How do the other examples arise? | [Binary matrices](lean/JSR/OrderedBinary.lean) and [multiplicative independence](lean/JSR/Independence.lean) |

For $c=5n+2$ with $n\ge 0$, the joint spectral radii are multiplicatively independent modulo the nonzero algebraic numbers. The [proof guide](audit/README.md) maps the paper to Lean and explains where the arguments differ.

## Reproduce the verification

The [clopen.solutions manifest](preprint.toml) links the disproof of OP-00163 to `JSR.Paper.negative`.

Use Git and [Elan](https://github.com/leanprover/elan). From the repository root, run

```sh
lake exe cache get
lake build
lake env lean lean/Audit.lean
lake env lean lean/Referee.lean
lake env leanchecker --fresh -v JSR
```

The project pins Lean and Mathlib to version 4.34.1. The two audit files check statements, proof dependencies and axioms. The last command replays the entire import closure of `JSR` in an empty Lean kernel environment using the compiled modules. See [Lean instructions](lean/README.md) for details.

## Build the preprint

Run these commands in [paper/](paper/) with pdfLaTeX and BibTeX.

```sh
pdflatex -no-shell-escape -halt-on-error -jobname=transcendental-jsr core.tex
bibtex transcendental-jsr
pdflatex -no-shell-escape -halt-on-error -jobname=transcendental-jsr core.tex
pdflatex -no-shell-escape -halt-on-error -jobname=transcendental-jsr core.tex
```
