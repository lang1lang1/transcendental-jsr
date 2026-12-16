# The Böttcher coordinate and its special values

The endpoint is [`JSR.phi_transcendental`](JSR/Special.lean). For every
positive rational `z`, its normalized coordinate is transcendental over
`ℚ`. The restriction to `z > 2` gives `JSR.specialValues`.

## Normalization

[`Coordinate.lean`](JSR/Coordinate.lean) defines the real function by
`phi z = z * exp (K (1 / z^2))`. The summable correction series telescopes.
`tendsto_cubic_roots` identifies the function with the limit in the paper
and `phi_cubic` proves the functional equation. The inequalities
`lt_phi` and `phi_sq_lt` imply the integer-part assertion `floor_phi` at
every positive integer. Applying `phi_cubic_iterate` with three iterations
accounts for the exponent 27.

[`ComplexCoordinate.lean`](JSR/ComplexCoordinate.lean) uses the principal
logarithm on the disc of radius one about one. The parameter map preserves
the disc of radius one half about zero. The logarithmic correction converges
uniformly there and is holomorphic in its interior. Its exponential at
`u^2` gives `G u`, analytic at zero with value one. This yields the complex
coordinate on `‖z‖ > 2`, the functional equation and the normalization at
infinity. Its restriction to positive real arguments in that domain agrees
with the limit.

## Transcendence of the function

[`Flat.lean`](JSR/Flat.lean) uses the positive inverse orbit of the parabolic
fixed point. Every positive real argument escapes to infinity under
`f(x) = x³ + x`. Pulling the logarithm of the coordinate back through a
finite iterate gives real analyticity on the entire positive axis and
`phi x > 1`. Let `x₀ = 1` and choose `xₙ₊₁ > 0` with `f(xₙ₊₁) = xₙ`. Then
`xₙ → 0`. For any fixed natural number `m`, the positive ratio

    (phi xₙ − 1) / xₙ^m

eventually contracts by a factor of at least two. Cubing expands the
distance from one by at least three, while `(xₙ / xₙ₊₁)^m → 1`.

[`FunctionTranscendence.lean`](JSR/FunctionTranscendence.lean) proves that
a polynomial `P ∈ ℂ[X,Y]` vanishing on the graph for all sufficiently large
real arguments is zero. The identity theorem extends the relation along
the positive axis. For nonzero `P`, remove the full power of `Y − 1` and
write the remaining polynomial as `X^m p(X) + (Y − 1) Q(X,Y)`, with
`p(0) ≠ 0`. Divide by `xₙ^m` on the inverse orbit. The second term tends
to zero while the first tends to `p(0)`, a contradiction. Clearing
denominators in a putative relation over `ℂ(X)` gives exactly this
polynomial obstruction.

## Auxiliary values

[`RationalJets.lean`](JSR/RationalJets.lean) proves the existence of
rational polynomials agreeing with `G` modulo any prescribed power of
`u`, with an analytic remainder. For `L = 3^n`, the functional equation
gives `G(u)^L ≡ Hₙ(u)` modulo `u^L`, where
`Hₙ(u) = u^L f^[n](1/u)`. Given a polynomial approximation `p` of order
`k < L` with constant term one, the correction
`p + (Hₙ − p^L)/L` raises its order of agreement by one.

[`Auxiliary.lean`](JSR/Auxiliary.lean) imposes `D² + 2D` homogeneous
conditions on `(D+1)²` coefficients, clears rational denominators, and
uses function transcendence to exclude an identically zero substitution.
Isolated zeros yield eventual nonvanishing. With `ω = phi z`,
`θₙ = 1 / f^[n](z)`, and `βₙ = Q(θₙ, θₙ ω^(3^n))`, the upper bound is

    ‖βₙ‖ ω^((D²+2D) 3^n) ≤ B.

[`Height.lean`](JSR/Height.lean) and [`OrbitHeight.lean`](JSR/OrbitHeight.lean)
derive a lower bound under algebraicity of `ω`. In the number field
`ℚ(ω)`, write `θₙ = bₙ/aₙ` and choose a nonzero integer `h` such that
`hω` is integral. Homogenize to total degree `2D` at

    (aₙ h^(3^n), bₙ h^(3^n), bₙ (hω)^(3^n)).

Each coordinate is integral and has house at most `S^(3^n)` for a fixed
`S`. The field norm of a nonzero algebraic integer has absolute value at
least one. Bounding all conjugates except the distinguished embedding by
the house gives

    1 ≤ ‖βₙ‖ ‖Q‖₁^d C^(D 3^n),

where `d = [ℚ(ω) : ℚ] − 1` and `C` is independent of `D` and `Q`.
[`Special.lean`](JSR/Special.lean) chooses `D > 0` with `ω^D > C`,
then sends the iterate to infinity. The upper and lower bounds are
incompatible.
