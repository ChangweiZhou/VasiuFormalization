# Actual cubic integrality and geometric fibres: checked tranche

Base commit: `4d3679ab810be2f6f8458515f877025e65134328`.

The actual projective Weierstrass cubic is reduced and integral over every commutative domain. Over an arbitrary commutative coefficient ring, its actual structure morphism is geometrically integral, and every geometric fibre is connected. These results require no discriminant, smoothness, flatness or Noetherian premise.

## Construction and exact scope

Reducedness is proved on the actual Proj stalks: the already proved homogeneous quotient domain gives reduced ordinary localizations, homogeneous localizations inject into them, and the actual Proj stalk isomorphism transfers reducedness. The existing irreducibility theorem then gives integrality over domains.

For every field K with an A-algebra structure, the actual coefficient-changed cubic is integral. The proved coefficient `IsPullback` identifies this cubic with any pullback of the original structure morphism along `Spec K → Spec A`. The pinned `geometrically_iff_of_commRing` equivalence covers every such base morphism. Integrality transfers across the resulting scheme isomorphism. Geometric connectedness follows from the irreducibility of each integral fibre.

Neither geometric conclusion nor a coefficient-pullback witness is a public hypothesis. The connectedness theorem concerns geometric fibres; it does not claim that the total space is connected over an arbitrary disconnected base.

## Public endpoints

All names have prefix `VasiuICM.WeierstrassCubic.`:

- `projectiveScheme_isReduced`
- `projectiveScheme_isIntegral`
- `structureMorphism_geometricallyIntegral`
- `structureMorphism_geometricallyConnected`

The first two require `[IsDomain A]`. The last two require only `[CommRing A]` and the actual curve `W : WeierstrassCurve A`.

## Verification

Two new named modules passed in two focused attempts. All four public axiom closures are exactly `propext`, `Classical.choice` and `Quot.sound`. The [focused index](../verification/cubic-geometric-fibres-20261007/INDEX.json) records exact accepted source, input, receipt and usable `.olean`/`.ilean` hashes; the [axiom log](../verification/cubic-geometric-fibres-20261007/axioms.log) preserves the output.

Both checks freshly qualified the unchanged 9,980-module external superset before and after compilation. Integral mathematically uses five historical project modules and the accepted original cubic-domain/irreducibility module; its validation deliberately checked ten historical modules plus that original producer. The geometric check uses and validates twelve historical modules plus thirteen accepted current producers. These are input scopes, not new proof counts.

The original cubic receipt lacks two newer metadata fields. A narrowly pinned read view derives them from the unchanged accepted source, original command/input digest and artifacts, retaining every original acceptance check. No success flag or mathematical premise was synthesized, and the original proof was not recompiled.

No rejected proof attempt or guard failure occurred in this tranche. One Integral preservation verifier stopped on catalog accounting because two old cubic artifacts became explicit selected dependencies; a separate corrected verifier proved the exact partition of the prior 31 extras into those two selected artifacts and 29 remaining extras. Original archive and failed operational evidence were retained.

Both private continuation archives passed independent byte readback and member-by-member restoration checks, including usable artifacts and the complete anchored predecessor chain. Exact identities, archive/manifest hashes and readback receipt hashes are in the focused index.

No whole-project build or CI acceptance is claimed.

## Remaining construction

The actual universal family already has historical proofs of properness, smoothness, a zero section, negation and the global tripling-formula morphism. Those proofs remain valid and are reused. The present tranche removes domain integrality and geometric integrality/connectedness obligations.

Compatibility of the existing zero section with the newly constructed coefficient morphism is next. The source-faithful genus-one/relative group or equivalent proved multiplication theorem, intrinsic torsion and full-basis schemes, their divisibility-forgetting maps, arbitrary prime-to-p cofinal levels and the actual all-level producer remain open. Unary tripling formulas and a pure 3-power tower do not supply those conclusions. K-CERT, the required production/quotient comparisons and final pre-abelian integral model remain unfinished.

The end-to-end task continues. No CM-reciprocity detour, Va3-interface weakening or caller-supplied conclusion is introduced.
