# AE.3 `H₀' → H'` π-localized group implementation report

Date: 2026-08-14

Scope: Target-O architecture inversion, Prompt 5

> **Status note (2026-08-15).**  This report records the Prompt-5 checkpoint
> of 2026-08-14.  Its statements below that a represented `GL(M)` constructor
> was absent are historical.  The addendum at the end records the subsequent
> finite-free based `GL` carrier and its bialgebra-level base-change theorem.

## Outcome

`RequestProject/Conditional/AE3PiLocalizedGroup.lean` implements the
source-exact direction of construction in Vasiu §4.3.6(3):

```text
H₀' over R₀[1/π]  ── base change ──>  H' over R[1/π].
```

`PiLocalizedAE3Group.SourceData` carries only:

- an actual represented affine group `Ambient0` over `R₀[1/π]`;
- an actual closed subgroup `H0Prime` of that ambient;
- the integral projector on `End_R₀(M₀)` and its idempotence.

The structure has no fields named `AmbientPrime`, `HPrime`, `projector0Pi`,
`projectorPrime`, or `ProjectorLiePrime`.  Each is constructed outside the
structure.

## Constructed group objects

`AmbientPrime` is `Ambient0.baseChange (R[1/π])`, and `HPrime` is
`H0Prime.baseChange (R[1/π])`.  Thus the source statement that `H'` is the
pullback of `H₀'` is represented by a definition, not by two independently
chosen groups and a compatibility proposition.

The ideal of `HPrime` is definitionally the base-changed Hopf ideal.
`mem_HPrime_points_iff` exposes the point-level universal property: over any
`R[1/π]`-algebra, membership in `HPrime` is equivalent to membership in
`H0Prime` after restriction along `R₀[1/π] → R[1/π]`.

No declaration in this layer mentions `IsFractionRing`, `genericFibre`, or
`toGenericFibre`.

## Module and projector alignment

The module carriers reuse Prompt 3:

- `M0Pi = R₀[1/π] ⊗[R₀] M₀`;
- `M = R ⊗[R₀] M₀`;
- `MPi = R[1/π] ⊗[R] M`;
- `moduleComparison` is the canonical equivalence between the two routes to
  `R[1/π]`.

The integral projector on `End_R₀(M₀)` is transported first to
`R₀[1/π]` and then along the same map that constructs `HPrime`.
`projector0Pi_idempotent` and `projectorPrime_idempotent` are theorems derived
from `LinearMap.baseChange_mul`.  The corresponding projector-Lie carriers are
the actual ranges of those constructed projectors.

The scalar-extended endomorphism carrier is kept explicit.  Identifying it
with every endomorphism of the scalar-extended module requires the usual
finite-projective comparison; no such equivalence is silently assumed.

## Explicit Target-O boundary

The project has no coordinate-Hopf construction of `GL(M)` for a general
finite free module.  Consequently `Ambient0` remains actual represented source
data and is not falsely advertised as a constructed `GL(M₀[1/π])`.
Likewise the module introduces no caller-selected `IsReductive` predicate.
The later source theorem interface must be indexed by these actual objects.

This is a `TYPE_FAITHFUL_BLUEPRINT` boundary, not a claim that the absent `GL`
constructor or scheme-theoretic reductivity theory has been formalized.

## Regression protection

`RequestProject/Audit/GateTests.lean` fails if:

- any `R[1/π]` ambient, subgroup, or projector becomes a structure field;
- the group objects stop using affine-group/closed-subgroup base change;
- the projectors stop using `LinearMap.baseChange`;
- a detached reductivity field appears;
- a fraction-field or old generic-fibre helper enters the module.

The focused Prompt-5 module and the 30-expectation gate regression suite build
under the pinned Lean 4.28 toolchain.

## Next dependency

Prompt 6 is now unblocked: introduce the load-bearing
`ComponentIdealFamily`, construct `H'` over every `(R/I_i)[1/π]`, and type
the local closures over `R/I_i`.

## Addendum, 2026-08-15 — represented finite-free ambient

`PiLocalizedAE3Group.SourceData` remains the generic compatibility interface
described above.  The stronger `PiLocalizedAE3Group.FreeSourceData` records a
finite index type, a genuine basis of `M₀`, the actual closed subgroup
`H0Prime`, and the integral projector.  Its `toSourceData.Ambient0` is
definitionally

```text
GeneralLinearCoordinate.affineGroup Index (R₀[1/π]).
```

Thus, for a finite free module with a chosen basis, the initial ambient is no
longer caller-selected.  `ambientBasePointsEquiv` identifies its base-valued
points with linear automorphisms of `M₀[1/π]`, while `HPrime` remains the
closed-subgroup base change of `H0Prime`.

The scalar-extension comparison in
`RequestProject/Concrete/GeneralLinearBaseChange.lean` has also been upgraded
from an algebra equivalence to an affine-group equivalence:

```text
coordinateBaseChangeBialgEquiv :
  S ⊗[R] Coordinate n R ≃ₐc[S] Coordinate n S.
```

`coordinateBaseChangeEquiv_counit` and
`coordinateBaseChangeEquiv_comul` prove the two required compatibilities, and
`coordinateBaseChangeBialgEquiv_tmul` records the expected formula on pure
tensors.  This is a `BialgEquiv`, not merely an `AlgEquiv` or an equivalence of
point sets.

The addendum does not make the generic `SourceData` disappear, provide a
basis-free represented carrier, formalize reductivity, or migrate the
component and global corrected-AE.3 packages.  The construction of the
π-localized contraction from `H0Prime`/`HPrime` is recorded separately in
`AE3_CONSTRUCTED_PI_CLOSURE_IMPLEMENTATION_REPORT.md`.
