# Rebuilt Vasiu milestone 28 — actual localization and affine module-map lifting

Parent remote milestone: 65033f6f5503b7c45b97467a1af6097793e3052c.

The ORIGINAL differential sheaf's actual affine top-to-basic-open restriction is proved to be a localized module map, using native Kaehler localization and the exact original affine differential-section restriction square. No clearing-denominator or kernel hypothesis is supplied.

For an actual affine morphism g, the corresponding ORIGINAL pushforward differential restriction is also proved to localize, using the genuine basic-open preimage identity and the just-proved source localization. It does not assume a pushforward quasi-coherence comparison or a sheaf trace.

A narrow affine module-map receiver constructs a genuine module-sheaf morphism from its global section map when the SOURCE canonical tilde counit is an isomorphism, and proves its global section map is literally the supplied map. No target counit isomorphism is needed. The source-isomorphism input remains explicit in this generic receiver: the next actual attachment must discharge it from the produced localizations. The exact existing baseline owners SheafIsoOfBasis and ModuleTildeFromLocalizedSections were rechecked unchanged as the prerequisite that converts such localizations into the source counit isomorphism.

All named checks used fixed Lean 4.28 limits, one job, and exited zero; printed axioms are contained in propext, Classical.choice, Quot.sound. The pushforward localization final check took 11.75 seconds. No aggregate or CI pass is asserted.

Still open: actual Spec-chart normalization of source localization/counit, lifting the original target-section trace, overlap equality, and global sheaf gluing. No numerical residue or Mittag–Leffler completion claim.
