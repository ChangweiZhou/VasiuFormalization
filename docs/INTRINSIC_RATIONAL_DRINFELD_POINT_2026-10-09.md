# An actual rational level-three point of the original Drinfeld tower

The previously checked rational nine-section group table now supplies an actual point of the genuine intrinsic Drinfeld basis functor. Its two generators satisfy the exact graph-product ideal equality defining the intrinsic divisor basis. The original chosen representing package classifies this point, giving a section of its original structure morphism.

The rational level-three structure morphism is consequently surjective, and its original representing algebra is nontrivial. The previously proved finite étaleness and flatness remain on the same package.

## Construction

`isDrinfeldBasisOver_id_of_kernel_sections` recovers the literal divisor equality from a disjoint exhaustive family of actual intrinsic kernel sections identified with the genuine group-law combinations. The proof uses the actual kernel pullback and the accepted étale graph-cover ideal theorem.

`rationalLevelSection_basisTuple` identifies the existing table with the exact quotient/remainder indices of the basis divisor. The already checked intrinsic level-three group isomorphism gives the disjoint cover. The resulting `rationalLevelThree_isDrinfeldBasis` creates the actual point `rationalLevelThreePoint`.

The original package's `classify` produces `rationalLevelThreeEvaluation`. Its spectrum is `rationalLevelThreeSection`, and `rationalLevelThreeSection_struct` proves it is a section. The resulting endpoints are `rationalLevelThree_struct_surjective` and `rationalLevelThreePackage_nontrivial`.

## Exact scope and next step

This result is over `StandardModularIntegralLevelThree.CoordinateRing ℚ`, definitionally the ring of the existing rational table. It does not descend the section to arbitrary coefficient rings, prove all levels nonempty, or prove transitions surjective. General unit-level geometric-fibre comparison and the additional group-structure argument needed for a `(Z/n)²` basis remain to be connected. The already accepted all-n field torsion cardinality, including even n, will be reused rather than reproved. Healthy-regular extension remains open.

## Verification

Both new producer files passed Lean 4.28.0: the generic exact-ideal converse in 4.440 seconds and the rational application in 8.497 seconds. Successful logs and source hashes are retained in `verification/intrinsic-rational-drinfeld-point-20261009/`. Existing algebra, group laws, finite étaleness, and package verification were reused.
