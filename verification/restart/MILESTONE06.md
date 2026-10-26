# Rebuilt quasi-finite dimension and valuation kernel

For a domain S quasi-finite over a ring R of dimension at most one,
`dimensionLEOne_of_quasiFinite` derives the actual dimension bound on S.
The proof contracts prime chains and uses native quasi-finite fiber dimension.
For normal noetherian local S, `valuationRing_of_quasiFinite_of_normal`
then constructs ValuationRing S; field stalks are included automatically.
There is no residue-separability hypothesis.

These are algebraic intermediate theorems: the actual smooth-relative-one
chart and original stalk hypotheses have not yet been attached. No original
all-stalk valuation or finite P1 map is claimed at this stage.

Final named kernel check exit0 in6.67seconds; both exported axiom reports use
only propext, Classical.choice, Quot.sound. Exact durable ea7784c prerequisites
AnthropicEtaleLocalNormal and AnthropicSmoothLocalNormal were separately
rechecked (28.84s and13.33s), unchanged bytes. Their copyright/provenance
headers remain in the already-published original sources.
