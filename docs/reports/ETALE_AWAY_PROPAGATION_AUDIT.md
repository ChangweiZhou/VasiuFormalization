# Étale-away propagation audit

## Misleading historical declarations

`EtaleAwayFromUniformizer.productFactor` and
`EtaleAwayFromUniformizer.selectedFactor` in
`RequestProject/Conditional/ActualCompletedLocalTheorem.lean` accept an algebra
equivalence `B ≃ₐ[A] F`.  Their proofs only invoke `Algebra.Etale.of_equiv`.
Consequently they transport étaleness from an algebra to an equivalent algebra;
they do **not** prove that a component of a genuine finite product is étale.
They are not suitable for the selected-factor step unless an equivalence with
the selected factor has independently been constructed.

## Genuine replacement

`RequestProject/Conditional/GenuineEtaleProductFactor.lean` introduces the
standard finite-product projection interface
`FiniteProductEtaleFactorPackage A ι F`, whose only conclusion is that each
factor of the single finite product `∀ j, F j` is étale when the product is.

The theorem `Algebra.Etale.factor_of_pi_equiv` first transports étaleness across
an actual decomposition `C ≃ₐ[A] (∀ j, F j)` and then applies the projection
fact at a specified index.  Thus its conclusion concerns an actual product
factor, not an algebra merely equivalent to the whole product.

## Remaining propagation work

The following requested constructions are not yet present:

1. localization of the raw product decomposition and comparison with the
   product of localized factors;
2. the localized adjacent action;
3. localization commuting with tame fixed subalgebras;
4. reverse induction through the raw invariant tower;
5. selected-stage étale-away propagation.

No tower-wide or selected-stage conclusion-bearing package was introduced.
