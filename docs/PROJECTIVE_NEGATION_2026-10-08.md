# Actual projective negation and origin geometry

`VasiuICM.WeierstrassCubic.projectiveNegation` is now a checked endomorphism of the original projective cubic over every commutative base ring. It realizes `[X:Y:Z] ↦ [X:-Y-a₁X-a₃Z:Z]`. This construction does not require ellipticity, a field or a reduced base.

The two actual invariant input domains are the original affine Z chart and D(n) in the original Y chart, with `n=-1-a₁u-a₃v`. The curve relation proves `(v,n)=1` in the actual Y-coordinate quotient, so these domains cover the whole cubic. The second map sends `u↦u/n`, `v↦v/n` and `n↦1/n`. The genuine localized intersection, normalized coordinate comparison and ring-map identities establish gluing and involutivity without assuming compatibility.

Checked public endpoints include `projectiveNegation_affine`, `projectiveNegation_y`, `projectiveNegation_over`, `projectiveNegation_involutive`, `projectiveNegationIso`, and `projectiveNegation_unique`. The actual origin section is fixed, proved by `projectiveNegation_origin` via its explicit factorization through D(n).

The tranche also prepares the genuine unit-law geometry. `yOriginSection_preimage_affine_eq_bot` proves that the actual origin section has empty preimage of the affine Z chart. `isEmpty_of_origin_eq_affine` and `origin_affine_hom_ext` turn this into a scheme-level empty-intersection argument. `leftOriginPair` and `rightOriginPair` are the actual ordered pairs (O,P) and (P,O), with both projection equations checked.

There are 37 focused queries across 33 distinct endpoints (four algebra declarations also occur in the global-consumer audit), with exact closures inside propext, Classical.choice and Quot.sound. The [index](../verification/projective-negation-20261008/index.json) retains exact endpoint names, source/artifact hashes, successful raw module logs, and the precise accepted prefixes of batches that later failed. No failed declaration is accepted and no extra axiom is introduced.

The preceding global addition and commutativity remain accepted. This checkpoint supplies the actual global negation involution and its origin specialization; the equation `P+(-P)=O` is still being constructed. The general left/right unit laws and associativity also remain open, so a complete group object is not yet asserted. Intrinsic arbitrary prime-to-p torsion/full bases, compatible arbitrary-level cofinality and the actual all-level pre-abelian producer remain required. The historical 3-power tower does not establish arbitrary prime-to-p cofinality.
