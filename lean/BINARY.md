# The binary pair

[OrderedBinary.lean](JSR/OrderedBinary.lean) proves the binary corollary of
[binary_pair.tex](../paper/binary_pair.tex) for the row order and shift
specified there. The declaration `JSR.Binary.Ordered.binary_pair` applies
to **every** valid factorization of each $P_s(c)$ and every odd prime
$\ell$ exceeding all final row lengths. The paper leaves these choices
free. `JSR.Binary.Ordered.exists_binary_pair` proves existence for every
positive integer $c$, including the factorizations and prime in the witness.

For the same pair of order $2\,239\,488\,\ell$, the entries are binary,
both determinants are one and all products of length at least $\ell-1$ are
strictly positive. Its joint spectral radius is $\Phi(196418c)^{27}$.
The result includes transcendence, failure of the finiteness property and
the equality and strict bound on normalized radii for every nonempty word.

## Increasing-order construction

Names in this section are relative to `JSR.Binary.Ordered`.

1. [OrderedShears.lean](JSR/OrderedShears.lean) factors a nonnegative
   integer $2\times2$ matrix of determinant one by subtracting the smaller
   row from the larger. The sum of the entries decreases. The symmetric
   powers and tensor slots give `ordered_factors_P`. A factor allowed by
   `Valid` is a permutation or is unitriangular with respect to a rank.
   Sorting that rank and inserting permutation matrices gives
   `ordinary_factorization`, with upper unitriangular factors in the
   numerical order. The existence theorem supplies lists of this form.
2. [OrderedWords.lean](JSR/OrderedWords.lean) starts row $i$ with $[i]$.
   The list product is in matrix order, so the rightmost factor acts
   first. In `letters`, `List.finRange d` traverses columns in increasing
   order. Each $j$ contributes $U_{ij}$ copies of the previous word in
   row $j$. The indices in `Fin d` start at zero. `pos_eq` sums $X^k$
   over positions of $j$, starting at zero. `F_cons` gives the left
   multiplier whose exponents are the starting positions of the copies.
   `Factor.step_zero_iff` proves equality of supports. The multiplier has
   signed monomial determinant. Evaluation at one fixes the final sign,
   giving $\mathcal F_s(1)=P_s(c)$ and
   $\det\mathcal F_s=X^{\iota_s}$ in `position_polynomial`.
3. [OrderedLift.lean](JSR/OrderedLift.lean) defines $\Pi e_y=e_{y+1}$
   and evaluates every polynomial entry at $\Pi$. With zero-based block
   index $i$ and residue representative $x$, the row number is $\ell i+x$.
   `B_apply` identifies the block with the sum of $\Pi^k$ over its
   positions. Negating the residue index transfers results on the
   opposite shift convention. Positions below $\ell$ give disjoint
   shifts within each block.
4. [OrderedFourier.lean](JSR/OrderedFourier.lean) uses the Vandermonde
   determinant at powers of a primitive root to prove invertibility of
   the Fourier matrix. `diagonalize` decomposes the lift in this basis,
   and `det_roots` gives
   \[
     \det B_s=\prod_{k=0}^{\ell-1}\det\mathcal F_s(\zeta^k).
   \]
   The product of the roots is one for odd $\ell$. This proves `det_B`.
5. [OrderedBounds.lean](JSR/OrderedBounds.lean) proves the action on
   block-constant vectors and the repeated row sums. For every product,
   `product_norm` gives $\|B_w\|_\infty=\|P_w(c)\|_\infty$.
   Norm independence gives the joint radius identity. Applying it to
   the constant family of each product gives `word_radius_eq`.
   `strict_periodic` uses the periodic radius formula and the strict
   deficit from [PaperProof.lean](JSR/PaperProof.lean).
6. [OrderedPositive.lean](JSR/OrderedPositive.lean) shows that a nonempty
   set invariant under a nonzero translation modulo the prime is full.
   Two distinct translates therefore increase the attainable cardinality
   by at least one until it reaches $\ell$. Each block contains the two
   shifts needed at each step by `Binary.P_ge_two`.

## Diagonal-first construction

The independent theorem `JSR.binary_pair` in [Binary.lean](JSR/Binary.lean)
has the same conclusions. It uses a different row order and a direct
determinant proof.

1. [BinaryFactors.lean](JSR/BinaryFactors.lean) proves `Binary.factors_P`
   for the evaluated matrices `evalPair Model.P c`. Write \(U(a)\) and
   \(L(a)\) for upper and lower elementary shears. The factors of the
   two-dimensional model have explicit decompositions
   \[
   W=U(1)L(1),\qquad M_+(c)=U(1)L(c-1)U(1),\qquad M_-(c)=M_+(c)^\mathsf{T},
   \]
   where \(M_\pm\) denotes `Model.middle` here. In each symmetric power,
   the number of occurrences of the distinguished coordinate ranks the
   basis vectors. A nonzero off-diagonal entry strictly increases this
   rank. This description of unitriangular factors passes to individual
   tensor slots. The other factors permute the indices. `Binary.P_ge_two`
   supplies the entrywise lower bound needed for mixing.

2. [BinaryLift.lean](JSR/BinaryLift.lean) represents each row by a word
   whose letter counts give the entries. At position \(k\), the letter
   \(j\) contributes one to the column \((j,x+k)\) of the lifted row
   \((i,x)\), with residues taken modulo \(\ell\). `Binary.row_flatMap`
   accounts for starting offsets when words are substituted for letters.

   In a unitriangular factor the diagonal letter comes first. Its lifted
   diagonal block is therefore the identity, and all off-diagonal blocks
   strictly increase rank. A permutation factor lifts to its Kronecker
   product with the identity. Thus `Binary.Factors.words` gives
   \(\det B=(\det A)^\ell\) for every positive \(\ell\), by multiplication
   of the lifted factors. This ordering removes the need for a separate
   diagonalization of the cyclic shift.

3. [BinaryPositive.lean](JSR/BinaryPositive.lean) uses a prime larger than
   every final word length. Positions in each row then give distinct
   residues, so `Binary.row_binary` proves the binary restriction.
   Each block contains at least two shifts. For a nonempty product of
   length \(n\), `Binary.reach_card` gives at least
   \(\min(\ell,n+1)\) attainable residues in every block, by
   `ZMod.cauchy_davenport`. This proves the stated uniform threshold.

### Spectral radii for the diagonal-first lift

[BinaryBounds.lean](JSR/BinaryBounds.lean) formalizes the block row-sum
identity as `Binary.Covers`. It is preserved under products in the order
\(A_{s_n}\cdots A_{s_1}\). Nonnegativity and surjectivity of the block
projection bound the largest absolute entries of the two products by
constant multiples of one another. Finite-dimensional norm equivalence
and `jsr_le_of_bound` give equality of joint spectral radii in the
Euclidean operator norm. Applying this result to constant families and
using `jsr_const_int` gives equal spectral radii for each word, including
the empty word.

For nonempty words, [ProductBound.lean](JSR/ProductBound.lean) bounds the
normalized spectral radius by the joint spectral radius using repeated
products. The inequality is strict because each normalized spectral
radius of a rational product is algebraic
([Finiteness.lean](JSR/Finiteness.lean)), while `Model.formula` and
`target_transcendental` give a transcendental joint spectral radius.

## Inspection

Run `lake build` from the repository root. Both theorems are available under `JSR`.

```lean
import JSR
#check JSR.Binary.Ordered.binary_pair
#print axioms JSR.Binary.Ordered.exists_binary_pair
#check JSR.binary_pair
#print axioms JSR.binary_pair
```
