# Surjective original level-forgetting transitions

The existing genuine level-forgetting maps between the original represented invertible levels are now finite étale and surjective. Their actual classifying ring homomorphisms are faithfully flat. These are the original maps that scale both sections by the quotient of the levels.

## Lifting the prescribed basis

A genuine geometric Drinfeld basis gives an injective modular index homomorphism, and every geometric section killed by the level has a unique such coordinate. This constructs the exact change-of-basis linear automorphism from an arbitrary lower basis to any prescribed lower basis.

The selectively reused, Apache-licensed SL₂ lifting theorem from `anthropics/fermats-last-theorem`, pinned at `6e837e75355538c7f80bab5b956861e86c4eacc2`, lifts determinant-one matrices to the integers. Mathlib's existing residue-ring unit-surjectivity theorem lifts the determinant. Together they lift every invertible two-by-two matrix modulo m to one modulo n whenever m divides n and both levels are nonzero. No coprimality between m and n/m is assumed.

Composing the lifted linear automorphism with the already constructed affine n-torsion basis gives a new upper basis. The exact modular reduction identity identifies its scaled original projective sections with the prescribed lower pair. The previously checked geometric divisor-basis theorem then gives the genuine upper divisor equality on the original curve.

## From points to the original tower

The actual forgetful transformation is surjective on algebraically closed field points. A generic representing-package lemma applies this to an algebraic closure of each residue field, yielding surjectivity of the original classifying scheme map. Existing finite étaleness supplies the finite étale surjective transition theorem, and the corresponding actual ring maps are faithfully flat.

The genuine geometric basis also closes the original torsion morphism's constant-rank statement: its finite-flat scheme rank equals n*n at every original base point whenever n is invertible in the coefficient ring. This strengthens the earlier canonical geometric-fibre-algebra dimension theorem without replacing the intrinsic kernel.

## Remaining scope

The original full-level covers and their genuine transitions now have surjectivity and faithful-flatness proofs. Their existing inverse-limit construction and universal property are retained. Further limit/model consumers, pairings, noninvertible levels, and healthy-regular extension remain separate obligations.

## Verification

Ten new Lean 4.28.0 producers passed the ordinary bounded compiler. Successful logs and source hashes are recorded in the accompanying manifest. Accepted torsion cardinality, group law, coefficient geometry, represented covers and lower-basis construction were reused without separate audit jobs or rebuilding donor algebra.
