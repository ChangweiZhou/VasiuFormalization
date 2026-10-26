# Rebuilt Vasiu milestone 31 — literal affine-chart counit and generic restriction

Parent remote milestone: 18d5a0476603a8bdfd60b23e7c200d1ed0bc1bad.

The source tilde counit is now proved invertible for the LITERAL restriction of the ORIGINAL pushforward differential sheaf to an actual affine target chart via its canonical fromSpec map. The proof transports genuine module localizations through the actual open immersion, including image-basic-open and coefficient equations. It does not replace restricted original differentials by a newly chosen differential sheaf, and assumes no counit/localization/quasi-coherence premise in the actual affine-morphism endpoint.

Separately, original affine differential sections now map to the SAME actual generic differential module with original K action, and this map is proved compatible with original restrictions. Native differential composition is proved by its universal derivation property, rather than taken as a comparison hypothesis.

The four named final files pass focused Lean 4.28 checks at fixed limits with only propext, Classical.choice, Quot.sound. No aggregate or CI pass is asserted.

Remaining local-map transport: identify actual chart global section module actions, lift the constructed target-section trace through the now-produced source counit, extend its generic formula to all overlap sections, and glue compatible local morphisms. Numerical residue and Mittag–Leffler completion remain unclaimed.
