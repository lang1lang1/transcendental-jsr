# Multiplicative relations among the coordinates

Let $\kappa=196418$, $f(x)=x^3+x$, $T(c)=c(1+\kappa^2c^2)$ and
$\Lambda(c)=\Phi(\kappa c)^{27}$. The identity $\kappa T(c)=f(\kappa c)$
gives $\Lambda(T(c))=\Lambda(c)^3$. The direct proof of independence
on disjoint orbits uses [transcendence of the function and its special
values](COORDINATES.md), Laurent coefficients and a multivariate
auxiliary polynomial.

## The Laurent coefficient

Write $D=3\,d/dt$, $W_a(t)=\exp(aK(t))$ and $\tau(t)=t^3/(1+t)^2$.
[LaurentJets](JSR/LaurentJets.lean) proves $DK(0)=1$ and
$D^nK(0)\in3\mathbb Z$ for $n\ge2$. Indeed, the derivatives at zero of
$\log(1+\tau^{\circ j}(t))$ are integers. Leibniz's rule preserves integral
derivatives under products and reciprocals of germs with constant one,
and the logarithmic derivative handles the logarithm. Iterating
$3K=\log(1+t)+K\circ\tau$ through $n-1$ steps suffices since
$K\circ\tau^{\circ(n-1)}$ has order at least $3^{n-1}>n$ for $n\ge2$.

[LaurentCoefficients](JSR/LaurentCoefficients.lean) applies Leibniz's rule
to $DW_a=aW_aDK$. Induction gives $D^nW_a(0)\in a^n+3\mathbb Z$.
Division by $3^n n!$ gives a nonzero rational coefficient whenever
$3\nmid a$. In [Laurent](JSR/Laurent.lean), substituting $t=x^{-2}$
into $x^aW_a(t)$ gives a polynomial $Q_a\in\mathbb Q[X]$ through degree
$\lfloor a/2\rfloor$ in $t$. The next term gives
$$
  x^{\epsilon_a}(\Phi(x)^a-Q_a(x))\longrightarrow\sigma_a\ne0,
  \qquad \epsilon_a=2(\lfloor a/2\rfloor+1)-a.
$$

## Separation of two orbits

Suppose $\Phi(x)^a=\Phi(y)^b$ for positive integers $x,y,a,b$.
Absorb factors of three in either exponent by advancing its orbit.
Write $x_n=f^{\circ n}(x)$ and similarly for $y_n$. The powers still
agree at every step. The difference $Q_a(x_n)-Q_b(y_n)$ tends to zero
and has bounded denominator, so the Laurent remainders eventually agree.
Since $\Phi(x_n)/x_n\to1$, multiplying their common absolute value by
$(\Phi(x)^{\epsilon_a})^{3^n}$ or $(\Phi(y)^{\epsilon_b})^{3^n}$ gives
positive finite limits. [SeparationLimits](JSR/SeparationLimits.lean)
deduces equality of the bases.

At positive integers both $\lfloor\Phi(x)\rfloor=x$ and
$\lfloor\Phi(x)^2\rfloor=x^2$ hold. Thus equal parities give $x=y$.
The mixed case $\Phi(x)^2=\Phi(y)$ would give $y=x^2$ and
$f(y)=f(x)^2$, impossible since $f(x)^2-f(x^2)=2x^4$.
[Separation](JSR/Separation.lean) concludes that the original orbits meet.

## A minimal relation

An algebraic product of powers of $\Lambda(c_i)$ gives an integer
relation among $\ell_i=\log\Phi(\kappa c_i)$ and at most one additional
rate $\log\omega$, where $\omega>1$ is algebraic. Use the product or its
reciprocal, with coefficient zero for the additional rate if the product
is one. Pair separation and special-value transcendence exclude relations
on two distinct indices. On a minimal dependent subset of size $d$,
all integer relations are proportional to a single vector $r$ with no
zero entries. Two entries have the same sign and at least one of them,
say $k$, corresponds to a cubic orbit. See [rates](JSR/MultiHeightRates.lean)
and [minimal dependence](JSR/MultiHeightMinimal.lean).

## A polynomial vanishing along the orbit

Put $S_w(n)=\exp(-w3^n)$ and $X_i(n)=1/f^{\circ n}(\kappa c_i)$.
The extra coordinate is $\omega^{-3^n}$. Each $X_i(n)^e$ has, to any
order $N$, an expansion in $S_{\ell_i}(n)$ with rational coefficients
$c_i(e,m)$, leading term of degree $e$ with coefficient one, and error
$O(S_{N\ell_i})$. For a cubic coordinate this follows by successive
division of analytic germs by $q(u)=u/G(u)$, since
$q(X_i(n))=S_{\ell_i}(n)$ and $G(0)=1$. See [MultiJet](JSR/MultiJet.lean).

[MultiHeight](JSR/MultiHeight.lean) supplies a constant $C>0$ such that
an integer polynomial $P$ of degree less than $D$ in each variable
satisfying $P(X(n))=O(S_{CD})$ vanishes eventually. Homogenize in each
coordinate and apply the number field norm to a nonzero integral value.
Bounds on all embeddings of the numerator and denominator then give
$1\le |P(X(n))|\,A(P)\,R^{D3^n}$ with $R\ge1$ independent of $P,D$.
Take $C=\log(R+1)$.

Choose $N=MD$ with $M\ell_i>C$ for all $i$. After multiplying the
expansions, group terms by weight $w=\ell\cdot m$, $0\le m_i<N$.
The $d-1$ integers $r_km_i-r_im_k$ for $i\ne k$ determine the weight.
There are $O(N^{d-1})$ weights and $D^d$ polynomial coefficients.
[MultiCount](JSR/MultiCount.lean) obtains a nonzero integer polynomial
canceling every group for large $D$. [MultiExpansion](JSR/MultiExpansion.lean)
gives the required bound and hence eventual vanishing. Expanding the
same polynomial to arbitrarily high order now forces the coefficient
at each fixed weight to vanish for all sufficiently large truncations.
Indeed, a least nonzero weight below the error threshold dominates all
larger weights.

## A coefficient that survives

[MultiLeading](JSR/MultiLeading.lean) changes the weights to $v$ by
setting $v_k=0$ and adding $\ell_k r_k/r_j$ to $\ell_j$ for a second
index $j$ of the same sign. Then $v_i>0$ off $k$, and equality of
$\ell$-weights implies equality of $v$-weights by minimality.
Among monomials with nonzero coefficient $a_e$, choose $b$ minimizing
$v\cdot e$, breaking ties by minimizing $L(e)=\sum_{i\ne k}\ell_i e_i$.

At weight $L(b)+\ell_k z$, a contributing exponent $m$ satisfies
$m\ge e$ coordinatewise and $v\cdot m=v\cdot b$. Thus $m_i=e_i$ off
$k$ and $L(e)=L(b)+\ell_k s_e$ for an integer $s_e=z-m_k\ge0$.
For $N\ge D$ and $N>z$ the entire coefficient is
$$
  \sum_{e:\,L(e)=L(b)+\ell_k s_e,\ 0\le s_e\le z}
       a_e\,c_k(e_k,z-s_e).
$$
The pairs $(e_k,s_e)$ are distinct since a relation vanishing at $k$
must vanish everywhere. If these sums vanished for every $z$, the
analytic germ $\sum_e a_e u^{e_k}q(u)^{s_e}$ over this layer would have
infinite order at zero. Substituting $u=1/x$ and clearing denominators
would yield a nonzero polynomial relation between $x$ and $\Phi(x)$.
[MultiJetFree](JSR/MultiJetFree.lean) excludes this. Hence one fixed
weight survives every sufficiently large truncation, a contradiction.

[RelationsClasses](JSR/RelationsClasses.lean) combines exponents on
intersecting orbits. For a class minimum $c_B$ and $c_i=T^{\circ h_i}(c_B)$,
the product is algebraic exactly when $\sum_{i\in B}3^{h_i}n_i=0$ for
every class. Distinct parameters congruent to two modulo five have
disjoint orbits because $T$ never takes that residue.
