# Geometric rank of the original universal intrinsic torsion

For the actual universal abelian scheme over the original modular coefficient ring, every geometric fibre of its literal n-torsion kernel has coordinate-algebra dimension n² whenever n is invertible in the base. The theorem applies to every morphism from the spectrum of an algebraically closed field, including even n. The existing finite étale kernel is retained.

## Actual coefficient change

The original projective coefficient morphism respects the genuine affine and Y-chart inclusions and the literal origin section. A coefficient map on the secant tensor-localization preserves both inputs and the actual secant sum. Schematic dominance of the existing secant open and separatedness prove global addition compatibility. Induction using the original multiplication-by-n construction proves compatibility for every n.

Pullback pasting then proves `projectiveTorsionCoefficient_isPullback`: the actual intrinsic kernel over the coefficient-changed curve is the categorical base change of the original intrinsic kernel. This theorem works over arbitrary commutative coefficient rings and imposes no extra rank, flatness, or splitting assumption.

## Rank on the literal geometric fibre

The Spec functor identifies K-algebra maps with actual scheme sections over K. For a finite étale scheme, its own global sections carry the algebra structure induced by its original structure map. The canonical affine isomorphism retains that map, so the accepted finite étale algebra theorem yields the dimension of this coordinate algebra as the number of actual geometric sections.

The kernel's proved coefficient cartesian square identifies those sections with the field-level kernel already counted in the preceding checkpoint. The universal multiplication theorem supplies finite étaleness. Thus the final consumer closes the geometric-fibre statement without assuming its rank or inserting a different torsion presentation.

Main endpoints:

- `WeierstrassCubic.projectiveAddition_coefficient`
- `WeierstrassCubic.projectiveMulByN_coefficient`
- `WeierstrassCubic.projectiveTorsionCoefficient_isPullback`
- `VasiuICM.finiteEtale_geometricFibre_rank`
- `StandardModularUniversalProjectiveCurve.universalAbelianScheme_torsion_geometricSections_card`
- `StandardModularUniversalProjectiveCurve.universalAbelianScheme_torsion_geometricFibre_rank_of_morphism`

## Remaining scope

The n² statement is about the canonical coordinate algebra of every actual geometric fibre. General full-level nonemptiness and surjectivity still require the torsion group-structure argument and its realization as a genuine divisor basis. Cardinality alone does not provide such a basis. A minimal licensed Anthropic group-structure producer has been located for that next step. Pairings, nonunit torsion and healthy-regular extension remain open. The original represented invertible-level tower is already finite étale, and its genuine rational level-three section remains available.

## Verification and provenance

Nine new producers passed the ordinary one-job Lean 4.28.0 checker; exact source hashes and successful logs are retained in `verification/intrinsic-geometric-rank-20261009/`. Accepted dependencies were reused without separate audit jobs. The canonical affine algebra construction retains the Apache-2.0 attribution to the pinned Anthropic proof from which it was adapted. Existing LICENSE and NOTICE files remain authoritative.
