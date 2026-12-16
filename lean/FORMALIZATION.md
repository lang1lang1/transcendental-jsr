# Proof map

The reference is [core.tex](../paper/core.tex) and the six sections it includes. Lean names below are relative to the namespace `JSR`. [PaperProof.lean](JSR/PaperProof.lean) assembles the path theorem using insertion and the marked interval. [Main.lean](JSR/Main.lean) assembles it using the telescoping identities and the complete-block extension. [Statement.lean](JSR/Statement.lean) gives the expanded polynomial and limit statements. The finiteness, binary and multiplicative results build on the same witness.

## Joint spectral radius and arithmetic

[Radius.lean](JSR/Radius.lean) uses Mathlib's `Matrix.Norms.L2Operator`. The equality `wordProd_opNorm` identifies the matrix norm with that of the continuous linear map on Euclidean space. The word $[s_1,\ldots,s_n]$ acts by $A_{s_n}\cdots A_{s_1}$. The maximum is over the full finite type `Fin n → α`. The alphabet is finite and nonempty.

For $a_n$ the maximum norm, `maxNorm_submul` proves $a_{m+n}\le a_ma_n$. [Limit.lean](JSR/Limit.lean) defines growth by the infimum of $a_n^{1/n}$ over positive lengths. A zero term makes all subsequent terms zero. Otherwise subadditivity of $\log a_n$ gives convergence, including the case where the infimum is zero. `tendsto_max_root` moves the root inside the maximum. [NormChoice.lean](JSR/NormChoice.lean) proves the same limit under any fixed linear identification of the matrix space with a real normed space.

[Problem.lean](JSR/Problem.lean) passes from an indexed pair to a `Finset` of distinct rational matrices. `jsr_range_eq` handles repeated letters. The rational entries are mapped to $\mathbb R$ before measuring the operator norm. `transcendental_iff_no_int_root` uses the fraction-field equivalence of algebraicity over $\mathbb Z$ and $\mathbb Q$. The quantifiers in `AlgebraicityQuestion` range over all positive dimensions and all nonempty finite sets. `op00163_limit` proves that the displayed maximum converges to a transcendental number for a set of cardinality two.

## Paths and the exact reduction

For [paths.tex](../paper/paths.tex), `true` denotes $+1$ and `false` denotes $-1$. A mask places a bit on each vertex. A selected edge starts at a true bit and requires a following false bit. [Matching.lean](JSR/Matching.lean) proves that its finite enumeration consists of exactly these masks. A free vertex contributes $z$ and a selected edge contributes $-t x_ix_{i+1}$. Specializing the partition sum at $(1,t)$ or $(z,1)$ gives $F_t$ and $C_z$. [Paths.lean](JSR/Paths.lean) proves both endpoint recurrences, the transfer matrix entry and the finite identity `Path.C_expand` by a two-by-two intertwiner over a commutative ring.

[Ratios.lean](JSR/Ratios.lean) obtains the infinite-past quotient as a limit of finite-path quotients by contraction. [Decimation.lean](JSR/Decimation.lean) proves that the product of three successive quotients divided by $1+t$ satisfies the transformed recurrence at $\tau(t)=t^3/(1+t)^2$. Uniqueness identifies this quotient. The residue classes can be summed in either order for every spacing prime to three. For the five triples $(j,e,m)$ in the table the parameter is $\tau^{\circ e}(t)$ and the weight is $m$.

| Spacing $j$ | Level $e$ | Weight $m$ | Dimension $(m+1)^j$ |
| --- | --- | --- | --- |
| 1 | 0 | 2 | 3 |
| 2 | 0 | 1 | 4 |
| 1 | 1 | 5 | 6 |
| 5 | 1 | 2 | 243 |
| 7 | 1 | 1 | 128 |

`Path.decimation` gives $D_t(E_s y,3p)=D_{\tau(t)}(y,p)$, even for nonminimal periods. [Boundary.lean](JSR/Boundary.lean) proves a bound of $2j$ per family before weighting. `Path.total` bounds the combined error by $52$ on any interval. The exponent $27$ is $2+1+3(5+2+1)$.

## Gap identities

The reference for this and the next section is [certificate.tex](../paper/certificate.tex).

* [Gaps.lean](JSR/Gaps.lean) defines $S_n$ by coefficient extraction in rational power series. The logarithm uses a path with $n$ sampled edges at degree $n$. [AnalyticPaths.lean](JSR/AnalyticPaths.lean) proves coefficient stability and evaluation at real parameters. `Gap.hasSum_localSeries` identifies the resulting series with `Path.L`. Thus the formal coefficients and the real deficit use the same paths.
* All sampled sites lie in $\mathbb Z$. For the identities it suffices that the unit-edge products have period $p$. `Gap.S_antiperiodic` identifies one edge period with half the sum over the doubled sign period. `S_one_count` and `S_two_count` count constant triples at spacings one and two. After the first vanishes the latter triples are exactly alternating strings of five signs. The resulting gaps have lengths two, three or four.
* [Compositions.lean](JSR/Compositions.lean) proves the sum over `Composition n` at every positive degree. The logarithm gives $1/k_1$, each transition $a,b$ gives $\binom{a+b-1}{b}$, and odd parts select disjoint edge intervals. The selected support has diameter at most $jn-1$. [Low.lean](JSR/Low.lean) groups subsets by their endpoints. A gap word is represented by its total span and the set of proper partial sums. `compositions_gap_sum` connects the two expansions directly.
* [Marked.lean](JSR/Marked.lean) assigns each mark the sites up to the next mark. `marked_next` proves invariance of sums under taking the successor. `gapCount_spec` counts actual occurrences, with both endpoints and every intervening gap checked. [Marked.lean](JSR/Marked.lean), [Fourth.lean](JSR/Fourth.lean) and [Fifth.lean](JSR/Fifth.lean) give `S_three`, `S_four` and `S_five` under the respective earlier vanishing assumptions.

### Degrees six and seven

Both proofs start from the logarithmic coefficients. [HighCoeff.lean](JSR/HighCoeff.lean) derives the two correlation expressions. [Weights.lean](JSR/Weights.lean) and [HighRows.lean](JSR/HighRows.lean) assign the resulting products to marks. After the first five coefficients vanish, five successive gaps span at least fourteen edges. Four gaps therefore determine the required future offsets. Write $Q=S_7+4S_6$.

#### Insertion proof of the high-order lemma

[HighByInsertion.lean](JSR/HighByInsertion.lean) proves `Gap.high_by_insertion` by strong induction on the specified positive **edge period**. It accepts nonminimal periods and does not assume periodicity of the signs at that period.

* **No double four.** In [BaseDecimation.lean](JSR/BaseDecimation.lean), the reduced gap rules and an existing mark imply that the specified edge period is a sign period. The bits recover $x$ as a translated expansion of $y$. [BaseDecimationSeries.lean](JSR/BaseDecimationSeries.lean) uses uniqueness of the convergent expansion of $D$ to transfer exact decimation to coefficients. In particular $S_3(x)=S_1(y)=0$. The five alternating signs in $y$ count exactly $2424$ and $4242$ in $x$, giving $S_6(x)=S_2(y)$ and $S_7(x)=-4S_2(y)$.
* **Local change.** [GapCut.lean](JSR/GapCut.lean) reads occurrences through the cut in a cyclic gap list. [CyclicWeights.lean](JSR/CyclicWeights.lean) sums weights assigned to the first selected mark. For either weight $F$, `windows_change` gives the change under $242\to2442$ as
  \[
  F(2442)+F(a244)-F(a242)+F(442b)-F(242b).
  \]
  This grouping absorbs the shorter supports into the weights. In [LocalInsertion.lean](JSR/LocalInsertion.lean) the change with neighbor $4$ is subtracted on each side. The deviations agree with the differences of the manuscript's long-support contributions relative to $4$. The two choices of neighbor are checked by kernel reduction. [Reflection.lean](JSR/Reflection.lean) proves the support bounds, reflection identity and neighbor values. Changing either neighbor from $4$ to $3$ adds four to the change in $S_6$ and zero to the change in $Q$.
* **Short cycles.** [ShortDecimation.lean](JSR/ShortDecimation.lean) shifts the $24$ cycle by one site and reduces it to the alternating period two. This gives $(S_6,Q)=(8,0)$. For $244$, [OrbitTrace.lean](JSR/OrbitTrace.lean) derives the characteristic equation for the product of the stabilized path quotients. [OrbitTraceProducts.lean](JSR/OrbitTraceProducts.lean) computes the trace and determinant for the orbit of length ten and both orbits of length five. [OrbitTraceCongruence.lean](JSR/OrbitTraceCongruence.lean) and [OrbitTraceFormula.lean](JSR/OrbitTraceFormula.lean) reduce the logarithms in $\mathbb Q[[X]]/(X^8)$. [OrbitTrace244.lean](JSR/OrbitTrace244.lean) proves that the ten-edge deficit is $8X^7$ in this quotient. The signs have antiperiod ten. `Orbit.ten_eq_half` identifies each coefficient with half the twenty-site sum, and `Orbit.half_period_series` sums this series to $D_t(x,20)/2$ for $0<t<1/5$.
* **Compression and induction.** The empty tail in `Cut` represents the single-two cycle. The insertion $24\to244$ fixes the two constants $-8,8$. For general neighbors `insert_four_direct` gives $\delta S_6=-4q$ and $\delta Q=8$, where $q$ counts neighboring fours with multiplicity. [CompressCycle.lean](JSR/CompressCycle.lean) finds a $2442$ around an occurrence of $44$, reads the whole specified period and removes one four. [GapRealization.lean](JSR/GapRealization.lean) realizes the shorter list by a two-sided sequence of edge period $p-4$. `low_across_cut` transports the lower equations in both directions. The counts of $44$ and of $2424,4242$ combined change by $1$ and $-q$ on reinsertion. Applying the induction hypothesis to the shorter sequence proves both identities.

#### Telescoping proof

[Transfers.lean](JSR/Transfers.lean) checks `four_gap_algebra` on the allowed four-letter patterns. The local weights are the target indicator sums plus differences of `transferSix` or `transferQ` on consecutive triples. These differences telescope by `marked_next`. [HighCounts.lean](JSR/HighCounts.lean) and `Gap.high` give the identities for all edge periods. [Insertion.lean](JSR/Insertion.lean) derives `insert_four` from these identities and the count comparison. [ShortPeriods.lean](JSR/ShortPeriods.lean) evaluates both short cycles separately by correlations.

## Uniform estimates and induction

[Majorant.lean](JSR/Majorant.lean) and [Evaluation.lean](JSR/Evaluation.lean) bound partial sums of absolute coefficients at radius $1/5$. The path logarithm has bound $1/2$, the coordinate correction $1/8$ and the combined series $11$. [Locality.lean](JSR/Locality.lean) gives lookback $\max(2n,7\lfloor n/3\rfloor)$ at degree $n$. On an interval of agreement only the initial sites can contribute a difference. [Tail.lean](JSR/Tail.lean) proves the pointwise and interval bounds $2^{28}t^8$ with no interval length factor.

[Windows.lean](JSR/Windows.lean) counts ends of fifteen-sign windows containing a constant triple, an alternating five, or a complete gap word in $22,33,232,434,44,2424,4242$. Both endpoint edges are required. `Path.delta_card` identifies this count with $\Delta$. [Classification.lean](JSR/Classification.lean) proves the dichotomy between a first nonzero coefficient at least four through degree six and $S_7\ge\Delta$ after those six vanish. A double four occupies ten signs and can affect at most six window ends. `admissible_iff_vanishing` gives the two directions of the zero criterion.

[Cycles.lean](JSR/Cycles.lean) uses the preceding fourteen signs as a vertex. Repeated vertices split a closed walk into two shorter ones, preserving sums of every fifteen-site weight, including for short periods. A walk without a repeated vertex has length at most $2^{14}$. [Polynomial.lean](JSR/Polynomial.lean) applies this argument to the polynomial minus the window cost times $t^7$. `Path.polybound` states the resulting inequality in terms of $S_n$.

[GapBits.lean](JSR/GapBits.lean) uses the next gap different from three to choose the bit. The local exclusions force alternation of twos and fours after deleting threes. `gap_bits` proves $d=3+b_{\rm next}-b$, and `mark_orbit` recovers the positions. `Path.reduce_good` recovers an expansion up to translation and divides the specified period by three. [FiniteClosing.lean](JSR/FiniteClosing.lean) recovers the phase from an admissible finite interval of length at least 24. It retains $3k$ sites with at most six discarded and extends to a period between $3k$ and $3k+12$. [Join.lean](JSR/Join.lean) adds at most four free letters.

[Runs.lean](JSR/Runs.lean) bounds the remainder on each good run, charging each run to a bad window. [Induction.lean](JSR/Induction.lean) performs strong induction simultaneously in the period and parameter range $0<t\le 2^{-35}$. At $\Delta=0$, strict positivity comes from the smaller period. At $\Delta>0$ the lower bound is $\Delta t^7(1-24\cdot 2^{28}t)\ge(13/16)\Delta t^7$. [Periods.lean](JSR/Periods.lean) expands a one-letter period repeatedly and bounds the total deficit by $13$. The averages converge to zero, which gives `Path.infimum`.

#### Extension on the marked interval

[MarkedClosingGaps.lean](JSR/MarkedClosingGaps.lean) enumerates all marks in $[L,R)$ when the sign interval $[L,R]$ is admissible and has length at least 24. It recovers the finite bits and proves the free word has no constant triple or alternating five. [MarkedClosing.lean](JSR/MarkedClosing.lean) uses `Clean.join` to add at most four letters. The phase and sign are chosen so the expanded periodic sequence agrees with the original on **all** of $I_0=[m_0,m_{k-1}+1]$. The endpoint after the last mark is included even when it lies in the next block. `MarkedInterval.length_eq` and `marked_closing` give
\[
 |I_0|=3k-1+b_{k-1}-b_0,\qquad |I_0|\le 3k\le p'\le 3k+12\le |I_0|+14 .
\]
At most three sites at each end are omitted. For a long proper run, $p'<2p$, so reduction by three permits induction. The losses of $14B$, $B$ and $6B$ give the long-run lower bound $-21B$. [MarkedInduction.lean](JSR/MarkedInduction.lean) combines this with $-23B$ on short runs. At $\Delta=0$ strict positivity comes directly from decimation.

[PaperProof.lean](JSR/PaperProof.lean) supplies the polynomial estimate from `high_by_insertion` to `period_bound_from_marks`. This proves `Paper.prop_path` and `Paper.infimum`, then `Paper.formula`, `Paper.path` and `Paper.negative`. [Referee.lean](Referee.lean) checks that the negative answer and the ordered binary theorem both use insertion and the marked extension.

## From paths to matrices

For [realization.tex](../paper/realization.tex), [Symmetric.lean](JSR/Symmetric.lean) uses sums of elementary tensors with a fixed number of second-coordinate entries. [Tensor.lean](JSR/Tensor.lean) implements permuted factors on finite function types. [Canonical.lean](JSR/Canonical.lean) proves the word formula, including the cyclic lane permutation. The designated entry equals the path product $\mathcal B_z$. Uniform entrywise bounds and finite-dimensional norm equivalence prove the two-sided comparison `Path.Realizes`.

[SharpNorm.lean](JSR/SharpNorm.lean) gives the factor two in the two-dimensional operator norm for $z\ge 2$. [TensorNormBasis.lean](JSR/TensorNormBasis.lean) identifies the Gram matrix of the orbit sums with their diagonal multiplicities. The total weight is $2^{26}$. [TensorNorm.lean](JSR/TensorNorm.lean) divides each basis vector by the square root of its weight. The resulting isometric embedding intertwines the tensor actions. In these orthonormal coordinates, `Model.tensor_norm` proves
$$
\mathcal B_z(w)\le \|A_w(z)\|_2\le 2^{26}\mathcal B_z(w).
$$
The word formula includes the empty word. The change of basis preserves the joint spectral radius by `Model.orthonormalAction_jsr`.

[PathRadius.lean](JSR/PathRadius.lean) compares a maximizing word of length $3^n$ with an expanded one-letter word at the same length. The limit exists for all word lengths, so this subsequence determines the joint spectral radius. [PeriodicRadius.lean](JSR/PeriodicRadius.lean) also gives the exact formula for the spectral radius of a periodic word by applying the uniform bounds to its repetitions.

[Return.lean](JSR/Return.lean) uses the two integer columns $(377,233)$ and $(-233,377)$ of a scaled rotation. Its determinant is $196418$. A scalar cancels from conjugation. The return factors are $W^{7-j}M_{\rm middle}W^6$. [Conjugation.lean](JSR/Conjugation.lean) proves simultaneous similarity. [Construction.lean](JSR/Construction.lean) uses the same formulas over $\mathbb Z[X]$ with parameters $X$ and $X((196418X)^2+1)$. The last index varies fastest. The two groups in the outer Kronecker product have dimensions $12$ and $186624$. Both determinants are polynomial units and both exponents are even. This gives determinant one identically and dimension $2\,239\,488$.

## Arithmetic and consequences

[COORDINATES.md](COORDINATES.md) details the direct proof for [coordinates.tex](../paper/coordinates.tex). Real inverse-orbit estimates prove function transcendence, and rational approximations and number field norms prove value transcendence. `target_transcendental` passes to the 27th power. [CoordinateConsequences.lean](JSR/CoordinateConsequences.lean) gives the complex orbit series and integer-part bounds.

[Reduction.lean](JSR/Reduction.lean) isolates the period estimate required for the matrix argument. `Path.nonnegative` supplies it in [Main.lean](JSR/Main.lean). The final statements require no additional mathematical input.

[BINARY.md](BINARY.md) describes the binary construction, and [RELATIONS.md](RELATIONS.md) gives the direct proof of multiplicative independence. [Independence.lean](JSR/Independence.lean) proves the specialized partition assertion of [relations.tex](../paper/relations.tex) as a consequence of the orbit classification. The classification itself follows from the multivariate argument in [Multi.lean](JSR/Multi.lean).
