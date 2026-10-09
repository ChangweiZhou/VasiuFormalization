# Flat base-change descent needed by Néron smoothening

The target is the original scheme statement: for a pullback square with a flat base map and locally finitely presented vertical maps, a smooth point of the base change maps to a smooth point of the original scheme.

The source is the Apache-2.0 proof at Anthropic pin 6e837e75355538c7f80bab5b956861e86c4eacc2. Its ring proof reflects the support of H1 of the cotangent complex and the free locus of differentials along flat local maps. Its geometric proof uses affine neighborhoods and the actual pullback square.

Lean 4.28 already contains the support, faithfully flat reflection, differential-module base change, and affine pullback APIs. The newer flat H1-cotangent comparison is extracted separately from the donor's exact Mathlib pin db584cd6d46c92f209a44c0f1c829460d327499d, with only its missing tensor and quotient support. Existing ideal maps and module tensor-quotient equivalences replace newer convenience wrappers.

All seven selected source modules now passed the ordinary bounded Lean 4.28 compiler. The exact scheme theorem is accepted; no smoothening conclusion is claimed yet. The successful logs and source hashes accompany the checked checkpoint. No accepted producer or separate audit was rerun.

Compatibility changes include explicit local scalar-tower instances for the older cotangent modules, the available convert tactic, and transport of affineness through the actual pullback isomorphism. Mathematical hypotheses and the donor exactness/five-lemma argument are unchanged.
