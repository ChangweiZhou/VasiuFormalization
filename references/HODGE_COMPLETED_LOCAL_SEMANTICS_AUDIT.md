# Hodge completed-local semantics audit

This audit concerns equation (6.4) and Proposition `prop:completed-local` in
`Vasiu_integral_models_streamlined.tex`.

## Exact pinned APIs

* `IsLocalHom (f : F) : Prop`, for a monoid-hom-like map, says that preimages
  of units are units.
* `IsLocalRing.ResidueField (R : Type*) [CommRing R] [IsLocalRing R] : Type*`.
* `IsLocalRing.residue : R →+* IsLocalRing.ResidueField R`.
* For `[IsLocalHom f]`,
  `IsLocalRing.ResidueField.map (f : R →+* S) :
  IsLocalRing.ResidueField R →+* IsLocalRing.ResidueField S`.
* Thus the exact residue-field map associated to the algebra homomorphism
  `theta : R →ₐ[O] S` is
  `IsLocalRing.ResidueField.map theta.toRingHom`, with an
  `IsLocalHom theta.toRingHom` instance.  Its required condition is ordinary
  `Function.Surjective`.
* `Algebra.FormallySmooth R A : Prop` is a class requiring projectivity of
  `Ω[A⁄R]` and vanishing (`Subsingleton`) of `H1Cotangent R A`.  Its lifting
  theorem concerns square-zero ideals.  This is the ordinary discrete
  algebraic notion, not an adic/topological definition.
* `Algebra.FormallySmooth.of_equiv (e : A ≃ₐ[R] B)` transports that ordinary
  notion across an algebra equivalence.
* `IsAdicComplete I M` expresses adic completeness.  `AdicCompletion I R` is
  Mathlib's concrete completion.  `Algebra.FormallySmooth` has results lifting
  maps *into* adically complete rings, for example
  `exists_adicCompletionEvalOneₐ_comp_eq`; these do not define a separate
  topological formal-smoothness predicate.
* `PowerSeries R` is notation for one-variable power series and
  `MvPowerSeries σ R` is the multivariable type.  Pinned Mathlib supplies
  `PowerSeries.instIsLocalRing` when appropriate.

The executable signature checks are in
`RequestProject/Scratch/LocalResidueAndSmoothnessAudit.lean`.

## Explicit answers

1. **Is `Algebra.FormallySmooth` ordinary discrete algebraic formal
   smoothness?** Yes. Its definition is via Kähler differentials and the first
   cotangent homology, equivalently square-zero infinitesimal lifting.
2. **Is there a separate adic/topological formally smooth notion?** No such
   predicate was found in pinned Mathlib. The adic-completion smoothness file
   proves consequences of ordinary formal smoothness for maps into complete
   rings; it does not introduce adic formal smoothness.
3. **Is smoothness of a local finite-type algebra detected from a power-series
   completion?** No pinned theorem with that conclusion was found.
4. **Does pinned Mathlib prove ordinary
   `Algebra.FormallySmooth O (PowerSeries O)`?** No instance or theorem was
   found. Polynomial and multivariable polynomial algebras have ordinary
   formal-smoothness instances, but the corresponding search for
   `PowerSeries`/`MvPowerSeries` returned none.
5. **What is the residue-field map associated to `theta`?** Exactly
   `IsLocalRing.ResidueField.map theta.toRingHom`.

## Completion predicate gap

Pinned Mathlib has the concrete type `AdicCompletion I A` and canonical maps,
but no `IsAdicCompletion` predicate identifying an arbitrary ring `R` as the
completion of `A`. The repaired interface therefore uses the narrow statement
`Nonempty (R ≃ₐ[A] AdicCompletion (IsLocalRing.maximalIdeal A) A)`.

## Counterexample to the old interface

Let `k → K` be a proper field extension. Both are complete Noetherian local
rings, their maximal ideals are zero, and the map is local. Consequently the
old maximal-ideal-modulo-square cotangent condition is vacuous. Nevertheless
the ring map is not surjective. Therefore cotangent surjectivity alone cannot
imply ring surjectivity. The old universal Cohen/Nakayama package was
mathematically overstrong.

The source avoids this counterexample because equation (6.4) is induced at the
same closed point: the two residue fields are identified and the induced map is
the identity. The repaired interface explicitly requires surjectivity of the
induced residue-field map.
