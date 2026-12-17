# Transcendental joint spectral radii and rational counterexamples to the finiteness conjecture

**李泽成** · 中国地质大学（北京） · [li_zecheng@email.cugb.edu.cn](mailto:li_zecheng@email.cugb.edu.cn)

**预印本** · Zenodo v1.0 · 2026 年 12 月 16 日 · [DOI 10.5281/zenodo.25294710](https://doi.org/10.5281/zenodo.25294710)

[预印本（PDF）](paper/transcendental-jsr.pdf) · [LaTeX 源码](paper/core.tex) · [English](README.md) · [论文与 Lean 对照](audit/README.md) · [验证记录](audit/replay.txt)

定理 1 用同一对矩阵回答了两个问题。这两个 $2\,239\,488$ 阶整数矩阵的元素严格为正，行列式均为一。它们的联合谱半径是超越数，因而给出了 [MF-10](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/matrix-functions-and-stability/MF-10) 的否定答案。任何非空有限乘积的归一化谱半径都达不到该值，因此这对矩阵也是非负有理矩阵有限性猜想的反例。

## Clopen 投稿记录

两个版本的论文正文相同，每个版本分别申报一个问题及其对应的 Lean 定理。下表列出 2026 年 12 月 17 日的 Clopen 状态。

| 问题 | Clopen 记录 | Lean 定理 | 源码提交 |
| --- | --- | --- | --- |
| [OP-00163](https://clopen.solutions/OP-00163/) · 代数性 | [v1](https://clopen.solutions/submissions/transcendental-joint-spectral-radii-and-rational-counterexamples-to-the-finiteness-conjecture/v1/) · Lean verified: disproved | [`JSR.Paper.negative`](https://github.com/lang1lang1/transcendental-jsr/blob/fe6b13c839024fd9954938f96c475368b5c44730/lean/JSR/PaperProof.lean#L44) | [`fe6b13c`](https://github.com/lang1lang1/transcendental-jsr/tree/fe6b13c839024fd9954938f96c475368b5c44730) |
| [OP-00161](https://clopen.solutions/OP-00161/) · 有限性 | [v2](https://clopen.solutions/submissions/transcendental-joint-spectral-radii-and-rational-counterexamples-to-the-finiteness-conjecture/v2/) · Solution claimed | [`JSR.Paper.op00161`](https://github.com/lang1lang1/transcendental-jsr/blob/393c1190f2930321c8235d31f1116fd8f1b495c8/lean/JSR/OP00161.lean#L9) | [`393c119`](https://github.com/lang1lang1/transcendental-jsr/tree/393c1190f2930321c8235d31f1116fd8f1b495c8) |

两个版本均已通过 Clopen 的 Lean 检查。管理员已确认 v1 的形式化命题与 OP-00163 一致，OP-00161 的命题对应关系仍待确认。v2 源码保留了 v1 的证明，并新增了直接对应 OP-00161 的定理。

## 反例构造

论文构造了一对整系数多项式矩阵。令 $f(x)=x^3+x$，对 $z>2$ 定义规范化 Böttcher 坐标 $\Phi(z)$。对每个正整数 $c$，都有

$$
\widehat\rho(P_+(c),P_-(c))=\Phi(196418c)^{27},
\qquad \Phi(z)=\lim_{k\to\infty}\left(f^{\circ k}(z)\right)^{1/3^k}.
$$

这个联合谱半径是超越数，而有理矩阵的任意非空有限乘积 $A_w$ 的归一化谱半径 $\rho(A_w)^{1/|w|}$ 都是代数数。因此，没有任何有限乘积能达到该联合谱半径。这就给出了有理矩阵有限性猜想的反例。论文还构造了一对具有相同联合谱半径的零一矩阵，二者行列式均为一，且所有足够长的乘积都严格为正。

## 阅读证明

| 数学问题 | Lean 源码 |
| --- | --- |
| 取 $c=1$ 时，反例的精确命题是什么？ | [有理矩阵集合与范数极限](lean/JSR/Statement.lean) |
| 如何构造多项式矩阵？ | [张量因子与基](lean/JSR/Construction.lean) |
| 为什么证明适用于任意周期？ | [间距插入](lean/JSR/HighByInsertion.lean)、[区间延拓](lean/JSR/MarkedClosing.lean)和[主定理](lean/JSR/PaperProof.lean) |
| 联合谱半径为何是超越数？ | [有理点取值的超越性](lean/JSR/Special.lean) |
| 如何得到更多反例？ | [零一矩阵构造](lean/JSR/OrderedBinary.lean)与[乘法独立性](lean/JSR/Independence.lean) |

当 $c$ 取遍 $5n+2$（$n\ge 0$）时，这些联合谱半径模非零代数数乘法独立。[对照指南](audit/README.md) 列出论文结论对应的 Lean 声明，并说明两者在证明方法上的差异。

## 复现形式化验证

[`main` 分支的提交清单](preprint.toml)和[本地重放记录](audit/replay.txt)对应 v1 的证明。安装 Git 和 [Elan](https://github.com/leanprover/elan) 后，在新克隆的仓库中执行 `git switch --detach fe6b13c` 选取 v1，或执行 `git switch --detach 393c119` 选取 v2。随后在仓库根目录执行以下命令。

```sh
lake exe cache get
lake build
lake env lean lean/Audit.lean
lake env lean lean/Referee.lean
lake env leanchecker --fresh -v JSR
```

项目将 Lean 和 Mathlib 固定在 4.35.0 版。两个审计文件检查形式化命题、证明依赖与公理。最后一条命令使用已编译的模块，在空内核环境中重放 `JSR` 及其全部导入依赖。详见 [Lean 项目说明](lean/README.md)。

## 编译论文

在 [paper/](paper/) 目录下用 pdfLaTeX 和 BibTeX 执行

```sh
pdflatex -no-shell-escape -halt-on-error -jobname=transcendental-jsr core.tex
bibtex transcendental-jsr
pdflatex -no-shell-escape -halt-on-error -jobname=transcendental-jsr core.tex
pdflatex -no-shell-escape -halt-on-error -jobname=transcendental-jsr core.tex
```
