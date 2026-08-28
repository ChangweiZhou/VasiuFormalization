# Completed adjacent-factor dichotomy report

## 1. Normalization/section audit

See `NORMALIZATION_SECTION_AUDIT.md`.  The decisive conclusion is that the map to `V` belongs to the completed tensor algebra and is constructed by the tensor universal property.  It must not be manufactured by extending `R → V` to `FractionRing R`, since that map may have nonzero kernel.

## 2. Is the completed tensor algebra normal in the source?

Not as an unconditional direct statement in `GST_src/ST.tex`.  The source-faithful reconstruction starts from a finite normal semilocal algebra and uses excellence to preserve normality on completion.  Thus normality requires the actual finite-normal/excellent completion hypotheses; it is not true for an arbitrary tensor product.

## 3. Standard excellence package

`ExcellentCompletedBaseChangePackage` records only:

* `completedNormal`;
* `completedFaithful`;
* `completedFinite`.

It contains no action, invariant identity, section, transitivity, quadratic data, parity, or étaleness conclusion.  `NormalLocalFactorPackage` is separately restricted to normality and domainhood of local factors.

## 4. Comparison with canonical normalization

The previously verified canonical normalization and its invariant action remain preserved.  No arbitrary comparison equivalence was added.  A direct construction of
`CompletedBaseChange ≃ₐ[R] CanonicalCompletedNormalization`
needs an additional honest theorem identifying `FractionRing R ⊗[R] Ĉ` with the total quotient algebra of a generally non-domain finite product `Ĉ`.  The present Mathlib `FractionRing` API is domain-oriented, so the requested comparison cannot be obtained from finiteness and normality alone in the stated generality.  The completed-factor dichotomy instead works directly on `Ĉ`, preserving its section as directed.

## 5. Selected factor construction

Verified declarations:

* `selectedFactorIndex`;
* `SelectedCompletedFactor`;
* `selectedCompletedFactorSection`;
* `selectedCompletedFactorSection_comp`.

The index is selected uniquely by the actual map to the local ring.

## 6. Algebra-valued selected section

`existsUnique_algFactor_of_map_to_local` upgrades the earlier ring-hom factorization to an `R`-algebra-map factorization.  The selected section is therefore an actual `R`-algebra map, not a fraction-field extension.

## 7. Factor normality and domainhood

Verified:

* `selectedFactor_finite`;
* `selectedFactor_local`;
* `selectedFactor_normal`;
* `selectedFactor_domain`;
* `selectedFactor_faithful` (using faithfulness of the actual base map to `V`).

Normal local factor inheritance is isolated in the narrow standard `NormalLocalFactorPackage`.

## 8. Actual two-factor product equivalence

`completedAlgebra_equiv_selectedFactor_prod` derives
`C ≃ₐ[R] SelectedCompletedFactor × SelectedCompletedFactor`
from the two-factor cardinality, exact stabilizer theorem, decomposition, and factor equivalence.  It is not assumed.

## 9. Swap action

`nonidentity_actsBySwap_under_selectedProductEquiv` proves coordinatewise that the nonidentity element acts by swap under the derived product equivalence.  It uses factor-projection functoriality and the order-two identity.

## 10. One-factor transported action

Verified:

* `oneFactorEquiv`;
* `selectedOneFactorAction`;
* `selectedOneFactor_isInvariant`.

The action is conjugated across the derived one-factor equivalence.

## 11. Trivial-action conclusion

The trivial branch invokes the preserved `oneFactor_isEtale_of_trivialAction`; the selected factor is étale.

## 12. Nontrivial quadratic generic fibre

`orderTwoAction_trivial_or_quadratic` lifts the actual nontrivial order-two action to fraction fields, applies the verified fixed-field theorem `isInvariant_fractionRing`, and constructs genuine `QuadraticGenericFiberData` via `QuadraticGenericFiberData.ofOrderTwoAut`.  No generic quadratic data is assumed.

## 13. Primary target status

`selectedCompletedAdjacent_trivial_or_quadratic` is proved.  It derives the factor-count split from transitivity and the order-two cardinality, derives the two-factor swap branch, and derives the one-factor trivial/nontrivial branch.  Its conclusion is:

* the selected completed factor is étale; or
* it has actual quadratic generic-fibre data.

The theorem does not assume one factor, two factors, swap, trivial action, or quadratic data.

The stronger first-bad-stage target was not introduced because it additionally needs the global first-bad-stage adapter and horizontal-parity input, which are beyond this completed adjacent-stage theorem.

## 14. FLT declarations

No FLT declaration was imported or backported.  The existing project-local `HenselianFiniteAlgebraDecomposition` and `HenselianFactorFunctoriality` interfaces remain the parametric standard inputs, as permitted.  No project/toolchain upgrade was made.

## 15. Partial section package

`PartialSectionedQuadraticNormalizationData` contains every field of `ActualSectionedQuadraticNormalizationData` except `horizontalEven`, and contains no étaleness field.  `withHorizontalEven` converts it to the already verified actual package once parity is supplied.

## 16. Axioms

`#print axioms` verification of the principal theorem, swap theorem, and action dichotomy reports only:

* `propext`;
* `Classical.choice`;
* `Quot.sound`.

## 17. Build and source scan

Full build: **successful, 8,083 jobs**.

The modified formalization files contain no `sorry`, `admit`, or `exact?`.  No custom axioms or unsafe declarations were added.
