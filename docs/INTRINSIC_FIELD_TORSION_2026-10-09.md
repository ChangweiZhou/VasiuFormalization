# Actual field-valued intrinsic torsion and geometric algebra rank

For an elliptic Weierstrass curve over an algebraically closed field K and every natural n whose image in K is nonzero, the literal kernel of the already constructed multiplication-by-n scheme morphism now has exactly n² K-valued sections. This includes even n.

## Identification of the original carriers and operations

The original Y/Z chart cover classifies every field-valued section of the actual projective cubic. The Y-chart point with V = 0 is the literal origin; every remaining section factors through the actual affine equation chart. This constructs `affinePointSectionEquiv` with the existing Mathlib affine point type.

The existing projective addition agrees with that affine point addition. The proof reuses the accepted secant, tangent and opposite-point section formulas. Tangent denominator cancellation is performed using the exact cleared slope relation. The zero, multiplication, and recursive n-fold addition comparisons refer to the already constructed group scheme.

The literal pullback defining the intrinsic kernel therefore gives `intrinsicFieldTorsionSectionEquiv` between its field-valued sections and the existing affine n-torsion subgroup. The accepted licensed all-n theorem from the pinned Anthropic division-polynomial slice supplies its n² cardinality; no torsion algebra or group law is replaced.

## Independent finite étale algebra bridge

`finiteEtale_finrank_eq_card_algHom` proves that a finite étale K-algebra C has rank equal to the number of K-algebra maps C → K, including the zero algebra. It reuses the decomposition into finite separable field factors, algebraic closedness, coordinate evaluations, and the general upper bound for algebra homomorphisms.

## Exact boundary

The intrinsic cardinality theorem concerns the original curve over K. Transporting the ring-level universal kernel through its actual coefficient base-change map is the next step. The algebra rank theorem is a generic bridge; this checkpoint does not yet identify every original universal geometric fibre with that field-level kernel or assert its constant rank.

Cardinality n² alone does not construct a (Z/n)² basis. General level nonemptiness and surjectivity, the requisite group-structure argument, pairings, nonunit torsion, and healthy-regular extension remain separate obligations. The previously published genuine rational level-three section and finite étale original represented tower remain available.

## Verification and reuse

Five new producers passed the ordinary Lean 4.28.0 checker. Their source hashes and successful logs are in `verification/intrinsic-field-torsion-20261009/`. Previously accepted dependencies and the licensed all-n cardinality theorem were reused without separate audit jobs or rebuilding the donor algebra. Existing upstream license and NOTICE files remain authoritative.
