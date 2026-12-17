# Transcendental joint spectral radii and rational counterexamples to the finiteness conjecture

**Zecheng Li** · China University of Geosciences (Beijing) · [li_zecheng@email.cugb.edu.cn](mailto:li_zecheng@email.cugb.edu.cn)

**Preprint** · Zenodo v1.0 · 16 December 2026 · [DOI 10.5281/zenodo.25294710](https://doi.org/10.5281/zenodo.25294710)

[Preprint (PDF)](paper/transcendental-jsr.pdf) · [LaTeX](paper/core.tex) · [中文导读](README.zh-CN.md) · [Paper to Lean](audit/README.md) · [Verification record](audit/replay.txt)

Theorem 1 gives a single pair of strictly positive integer matrices of order $2\,239\,488$ and determinant one that answers two questions. Their joint spectral radius is transcendental, resolving [MF-10](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/matrix-functions-and-stability/MF-10) in the negative. No nonempty finite product attains it after normalization, so the pair also disproves the finiteness conjecture for nonnegative rational matrices.

## Clopen submissions

Both versions contain the same paper. Each submission identifies one problem and the Lean theorem that disproves it. The table gives the Clopen status on 17 December 2026.

| Problem | Clopen record | Lean declaration | Source commit |
| --- | --- | --- | --- |
| [OP-00163](https://clopen.solutions/OP-00163/) · Algebraicity | [v1](https://clopen.solutions/submissions/transcendental-joint-spectral-radii-and-rational-counterexamples-to-the-finiteness-conjecture/v1/) · Lean verified: disproved | [`JSR.Paper.negative`](https://github.com/lang1lang1/transcendental-jsr/blob/fe6b13c839024fd9954938f96c475368b5c44730/lean/JSR/PaperProof.lean#L44) | [`fe6b13c`](https://github.com/lang1lang1/transcendental-jsr/tree/fe6b13c839024fd9954938f96c475368b5c44730) |
| [OP-00161](https://clopen.solutions/OP-00161/) · Finiteness | [v2](https://clopen.solutions/submissions/transcendental-joint-spectral-radii-and-rational-counterexamples-to-the-finiteness-conjecture/v2/) · Solution claimed | [`JSR.Paper.op00161`](https://github.com/lang1lang1/transcendental-jsr/blob/393c1190f2930321c8235d31f1116fd8f1b495c8/lean/JSR/OP00161.lean#L9) | [`393c119`](https://github.com/lang1lang1/transcendental-jsr/tree/393c1190f2930321c8235d31f1116fd8f1b495c8) |

Both versions passed Clopen's Lean checks. A curator confirmed that the v1 theorem matches OP-00163. Confirmation for OP-00161 is pending. The v2 source retains the v1 proof and adds the theorem for OP-00161.

## The counterexample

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

The [manifest on `main`](preprint.toml) and the [local replay record](audit/replay.txt) cover the v1 proof. To reproduce a specific submission, use Git and [Elan](https://github.com/leanprover/elan). In a fresh clone, run `git switch --detach fe6b13c` for v1 or `git switch --detach 393c119` for v2. Then run the following commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean lean/Audit.lean
lake env lean lean/Referee.lean
lake env leanchecker --fresh -v JSR
```

The project pins Lean and Mathlib to version 4.35.0. The two audit files check statements, proof dependencies and axioms. The last command replays the entire import closure of `JSR` in an empty Lean kernel environment using the compiled modules. See [Lean instructions](lean/README.md) for details.

## Build the preprint

Run these commands in [paper/](paper/) with pdfLaTeX and BibTeX.

```sh
pdflatex -no-shell-escape -halt-on-error -jobname=transcendental-jsr core.tex
bibtex transcendental-jsr
pdflatex -no-shell-escape -halt-on-error -jobname=transcendental-jsr core.tex
pdflatex -no-shell-escape -halt-on-error -jobname=transcendental-jsr core.tex
```
