# Multiplication-by-a-unit proof slice

Prepared 2026-10-09; checked incrementally with the coordinated Lean 4.28 runner.

Verified so far: modules 1 and 2 passed in tag 20261009T032846Z;
modules 3, 4, and 5 passed in tag 20261009T033110Z. The full donor
square-zero rigidity argument is included in the verified module 5.
Modules 6, 7, and 8 passed in tag 20261009T033434Z. Thus the generic
intrinsic multiplication and actual-kernel finiteness theorems are checked.
Concrete universal consumers 9-10 passed in tag 20261009T033715Z. All ten
Lean modules below are checked. No flatness result is claimed.

## Immediate compiler order

1. RequestProject/Reuse/AnthropicRelativeGroupLaw.lean
   Depends only on Mathlib Morphisms.Smooth, Morphisms.Proper, and
   CategoryTheory.Monoidal.Cartesian.Grp_.
2. RequestProject/Reuse/AnthropicRelativeGroupLawKernel.lean
   Depends on 1 and Mathlib AlgebraicGeometry.Pullbacks.
3. RequestProject/Crystalline/AnthropicRelativeGroupLawBridge.lean
   Depends on 2 and the existing checked MultiplicationByN -> GroupSchemeOver.
   Endpoint: actual donor schemeNsmul n equals actual intrinsic mulByN n.
4. RequestProject/Reuse/AnthropicFormallyUnramifiedCompat.lean
   Independent of 1-3; extracts the missing infinitesimal uniqueness criterion
   and derives local quasi-finiteness from formal unramifiedness and finite type.
5. RequestProject/Reuse/AnthropicRelativeGroupLawSquareZero.lean
   Depends on 2 and LinearCombination. This is the actual donor rigidity proof.
6. RequestProject/Reuse/AnthropicMultiplicationQuasiFiniteField.lean
   Depends on 4-5. Endpoint: local quasi-finiteness over a field when n is a unit.
7. RequestProject/Reuse/AnthropicRelativeGroupLawFibre.lean
   Depends on 2, ResidueField, and Morphisms.QuasiFinite. Ports the actual fibre
   group, nsmul comparison, and fibrewise local quasi-finiteness transfer.
8. RequestProject/Crystalline/InvertibleMultiplicationQuasiFinite.lean
   Depends on 3,6,7, the accepted TorsionScheme, and ZariskisMainTheorem.
   Endpoints for any commutative R:
   locallyQuasiFinite_mulByN_of_isUnit needs LocallyOfFiniteType G.hom;
   isFinite_mulByN_of_isUnit additionally needs IsProper G.hom.
   isFinite_torsion_of_isUnit then proves finiteness of the actual intrinsic
   kernel's structure map by the literal pullback-snd base-change instance.
   Neither endpoint needs Noetherianity, point counts, a Weierstrass-specific
   representation, or an isogeny hypothesis.
9. RequestProject/Vasiu/StandardModularUniversalIsogenyInput.lean
   Depends on 3 and StandardModularUniversalAbelianScheme. Produces the donor
   abelian property bundle on the actual universal curve, including connected
   topological fibres; also coordinate-ring Noetherianity for Noetherian R.
10. RequestProject/Vasiu/StandardModularUniversalMultiplicationFinite.lean
    Depends on 8-9. Specializes actual finiteness/local quasi-finiteness to
    the universal curve, including every positive n over the rational model.

## Remaining flatness bridge

No new mathematical assumption is needed to match the donor interface.
The original scheme carrier, structure map, commutative law, every multiplier,
and the actual geometry hypotheses have explicit source producers above.

What is not yet ported/checked is the donor's flatness proof:
- S_GoodReductionJacobian_RelativeGroupLaw_flat_schemeNsmul_of_isFinite_of_field
  needs the donor regular-local/miracle-flatness theorem,
  smooth-stalk regularity, zero-dimensional finite-morphism stalk fibres,
  equal stalk dimensions under a finite endomorphism, and integrality of
  the smooth connected field group.
- S_GoodReductionJacobian_RelativeGroupLaw_flat_schemeNsmul_of_isFinite_of_abelianSchemePropertyBundle
  then uses its fibre-stalk quotient identifications and the local
  fibrewise-flatness criterion. Its substantive ring hypothesis is Noetherian.
- The universal coordinate algebra satisfies that hypothesis whenever the
  original R is Noetherian. The requested unit of the multiplier is a unit
  in CoordinateRing R; invertibility in R is sufficient by algebraMap.
- Once that actual flatness producer is ported, the already retrieved
  AbelianIsogeny definition is exactly the conjunction of its Flat conclusion
  and endpoint 8's LocallyQuasiFinite conclusion, on the identical mulByN.
  Existing torsionFiniteFlat_of_isogeny propagates this to every prime power.

This unit-multiplier route does not prove the residue-characteristic p case
on an arithmetic base where p is not invertible. It does not prove a full
all-level moduli tower or Vasiu's healthy-regular extension theorem.

