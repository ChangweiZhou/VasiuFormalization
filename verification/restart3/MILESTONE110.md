# M110 — Global native H1 vanishing for original positive identity divisors

For every field K and original relative-dimension-one abelian scheme over Spec K, the underlying additive sheaf of the original O((n+1)e) has subsingleton native H'1 on the whole carrier, for every n. The proof constructs a finite parameter map compatible with the supplied original identity chart, derives numerical boundary surjectivity from unit-weight readback, turns each original overlap cochain into a difference of actual local divisor sections, and combines the actual affine-chart H1 vanishings through Mayer–Vietoris.

PositiveDivisorOverlapDifference first proves the explicit overlap coboundary formula from numerical surjectivity, using the already checked module-isomorphism cochain transfer. OriginalPositiveDivisorFieldH1 supplies that surjectivity and all geometric inputs, rather than assuming them. Neither endpoint assumes principal-parts acyclicity, blanket Ext-forget injectivity, or the desired H1 vanishing. No vanishing for O_X itself is claimed.

The two immutable focused candidates passed Lean 4.28.0 under unchanged 180-second, 200000-heartbeat, 6500-MB, single-worker limits. Both printed axiom sets are exactly propext, Classical.choice, and Quot.sound. Published sources are byte-identical to the successful candidates. The existing OriginalBoundaryNumericalSurjective dependency was also checked at its exact recovered remote bytes; it is not a new source claim.

Relative H0 base change/local freeness and the global arbitrary-base divisor pullback comparison remain open at this milestone. No proper-coherent finiteness or perfect-complex premise is inserted.
