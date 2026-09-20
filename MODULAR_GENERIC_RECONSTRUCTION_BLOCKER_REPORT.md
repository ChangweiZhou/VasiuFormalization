# Round 2: generic-cover / adjoint / toric-target reconstruction audit

## Outcome

`C` and `I` have **not** been revalidated at the prime-to-`p` production datum.
No work on `K` was started.

The finite-level extension-property error from Round 1 remains removed, but a
second, independent defect remains in the live production path:

```lean
StandardModularHeckePrimeToPModel.ModularPrimeToPICM.heckeBoundary
```

is constructed using `StandardModularGenericBoundary.boundaryOfGeneric`.  That
boundary assigns `X.genericObject`—the generic fibre of the full prime-to-`p`
model—to every group, datum, and finite adelic level at the modular reflex
prime.  Thus it is still level-blind and datum-blind.  In particular, the
current `heckeModularTransferData` does not contain the exact generic Shimura
objects requested in this round.

The sorry-free module
`RequestProject/Vasiu/StandardModularHeckeBoundaryLevelAudit.lean` records this
fact at the exact production indices.

## Exact production generic indices

For `p ≥ 5`, modular M1 consumes:

1. **Hodge/source cover**
   - group: represented `GL₂` (`ModularCurveShimura.rationalGroup`);
   - datum: `.cover`;
   - finite adelic level:
     `standardModularCoverPrimeToPFiniteAdelicLevel p hp (three p hp five_le_p)`,
     i.e. `GL₂(ℤ_p) K^p(3)`.

2. **Adjoint/base datum**
   - group: represented `PGL₂` (`ModularCurveShimura.adjointGroup`);
   - datum: `.adjoint`;
   - finite adelic level:
     `standardModularAdjointPrimeToPFiniteAdelicLevel p hp (three p hp five_le_p)`,
     the image of the cover level under `GL₂ → PGL₂`.

3. **Toric target**
   - group: represented `GL₂ × Gₘ` (`ModularCurveToricTarget.group`);
   - datum: `.target`;
   - finite adelic level:
     `toricTargetPrimeToPFiniteAdelicLevel p hp (three p hp five_le_p)`,
     the product of the cover level with the assembled principal-level-three
     idele subgroup.

4. **Repeated cover index**
   - the cover at `coverPrime`; this is legitimately the same index as the
     cover at `basePrime`, because the two prime records are equal.

The full integral model additionally carries quotients indexed by all compact
open subgroups of `PGL₂(𝔸_f^p)`.  Its distinguished level-three quotient is
isomorphic to the integral fine level-three modular scheme; the full object is
not that quotient.

## Mathematical classification of the current identifications

### Cover at `basePrime` versus cover at `coverPrime`

These are genuinely the same index.  This equality is legitimate.

### Toric target versus cover

The data and groups are different.  The projection should induce a canonical
isomorphism at the exact production level only after proving that

```text
ℚ× \ 𝔸_f× / H_tor
```

is a singleton and transporting that computation through exact canonical-model
uniformizations.  The repository proves the local level description and the
last residue calculation `(ℤ/3)× = {±1}`, but it does **not** prove the global
idele factorization/class-set theorem or the resulting scheme isomorphism.
Therefore the present equality is not usable.

### Cover versus adjoint

These are not equal objects by reflex-field equality.  The adjoint object must
be obtained through the finite quotient induced by the central isogeny
`SL₂ → PGL₂` (equivalently the relevant central quotient of the modular cover)
at the exact image level.  The repository proves the represented central
isogeny and exact levels, but does not construct this quotient canonical model.
Therefore the present equality is not usable.

### Full prime-to-`p` model versus any finite level

The finite-level scheme is a compact-open quotient of the full object.  It is
not the full object itself.  The current boundary identifies their generic
roles by definition, so it cannot be load-bearing for the requested transfer.

## The single exact missing theorem

The first theorem needed to construct `C`, and therefore the theorem currently
blocking both `C` and the subsequent construction of `I`, is:

> **Exact toric projection theorem at production level.**  The morphism of
> canonical models over `ℚ` induced by
> `ModularCurveToricTarget.toCover : GL₂ × Gₘ → GL₂`, from the target at
> `toricTargetPrimeToPFiniteAdelicLevel p hp (three ...)` to the cover at
> `standardModularCoverPrimeToPFiniteAdelicLevel p hp (three ...)`, is an
> isomorphism; its proof must factor through an actual proof that
> `ℚ× \ 𝔸_f× / H_tor` is a singleton.

This exact theorem is not present in the repository.  The nearest existing
results are only:

- triviality of the target Hodge morphism on the `Gₘ` factor;
- the exact product-level formula;
- surjectivity of the level projection;
- `(ℤ/3)× = {±1}`.

They do not include `𝔸_f× = ℚ× · Ẑ×`, do not define/prove singletonness of the
required double quotient, and do not produce a scheme-level canonical-model
isomorphism.  Reusing
`boundaryOfGeneric_functoriality_hom_isIso` would prove the desired `IsIso`
only because the source and target were assigned the same carrier; the new
audit proves exactly that dependence, so it is rejected.

## Consequences for `C` and `I`

The old `C` implementation transports a target component using an `IsIso`
provided by the level-blind boundary.  A mechanical reindexing to
`heckeModularTransferData` would have the same defect.  Hence `C` is not counted
as revalidated.

Because `C` is not closed, `I` was not rebuilt.  Independently, the old `I`
implementation assumes that the entire cover model is connected and takes its
whole-scheme component.  `ModularPrimeToPICM` supplies neither connectedness of
the full source model nor a represented integral component selected by the
standard Hodge/base point.  Thus it cannot be reused without a component-closure
construction.

The honest source-field count remains **4/17** (`E`, `A`, `hrestrict`, `hp2`),
not 6/17.  No claim about `K` is made.
