# M111 — Original identity-divisor pullback comparison for arbitrary base change

For an original relative-dimension-one abelian scheme A over an arbitrary scheme S and any morphism g:T→S, the native module-sheaf pullback of O(ne) is isomorphic to the original identity-divisor module O(ne_T) of the actual base-changed abelian scheme, for every natural n. The resulting isomorphism preserves the canonical effective section through the native pullback-unit isomorphism.

The seven checked producers/consumers are:
1. ArbitraryBaseSaturatedCartierChart: regular saturated identity charts without requiring the base to be affine.
2. OpenTensorChartCartierEquation: regular kernel-equation transport across a genuine cartesian open chart.
3. OpenTensorChartParameterReadback: equality of the literal transported section, derived from the actual projection square.
4. RefinedIdentityCartierEquation: the original regular equation stays the same equation on the genuine affine chart of arbitrary base change.
5. OriginalBaseChangeIdentitySquare: the constructed section is literally the original base-changed group identity.
6. OriginalMatchedCartierEquationCover: every target point has matched original/target affine equations, including off-identity charts; no cover or target equation is assumed.
7. OriginalIdentityDivisorPullbackIso: glues the produced matched positive frames via the checked effective-section cancellation receiver, using actual target-section injectivity.

All seven immutable focused candidates passed Lean 4.28.0 under unchanged 180-second, 200000-heartbeat, 6500-MB, single-worker limits; every exported axiom print contains only propext, Classical.choice, and Quot.sound. Published sources match the successful candidate bytes. Necessary named dependency oleans were built only for actual downstream imports.

This is divisor-sheaf pullback, NOT pushforward base change. Relative H0 local freeness, its expected rank, proper cohomological finiteness, and arbitrary-base H0 comparison remain genuine next obligations. No flatness assumption on g, desired ideal comparison, or cohomological conclusion is introduced.
