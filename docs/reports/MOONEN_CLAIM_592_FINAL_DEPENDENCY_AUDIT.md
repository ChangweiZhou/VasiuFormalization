> **STATUS ROLLBACK.**  The headline verdicts in this document are withdrawn.
> `PROJECT_STATUS.md` is authoritative.  Every Moonen-facing endpoint in this
> repository is classified **blueprint**: it specifies what must be supplied to
> prove the corresponding claim and is quantified over abstract semantic
> signatures whose meaning the caller chooses.  Read "proved", "resolved",
> "closed" or "final" below as "blueprint" unless `PROJECT_STATUS.md` says
> otherwise.  Target M (actual Shimura-theoretic instantiation) is open.

# Final dependency audit for corrected Moonen Claim 5.9.2

## Classification

**Reduced to exact standard and source-specific interfaces.**

The project proves a concrete corrected reductive-closure proposition, and the
case evidence is load-bearing.  It does not instantiate every source-specific
Vasiu object from the original geometric situation.  Consequently the result
is not classified as fully internal and is not described as unconditionally
resolved.

## Internally constructed or proved

- the finite compatible-family coordinate algebra
  `FiniteAffineAmalgamDiagram.globalCoordinateAlgebra`;
- extensionality of that equalizer;
- the logical three-case split;
- conversion of each selected case's evidence into the compatibility token
  required to construct the local descent data;
- the mixed-range generic-action equality from the common actual `AUT^{ss}`
  torus;
- selection of the easy or mixed numerical recovery cone;
- normalized-root family equality from common integral root matrices and the
  supplied Chevalley formula data (in the imported normalized-root module);
- assembly of common torus and normalized roots into geometric-fibre equality;
- finite induction for actual torus-Lie congruence;
- the final conjunction of smoothness, reductivity, and closure equality.

## External standard theorem interfaces

1. **Odd-prime standard-`sl₂` central-isogeny theorem** — indexed by the actual
   homomorphisms to `AUT^{ss}`, actual standard root-`sl₂` subalgebras,
   oddness, smoothness, and dimension.
2. **Maximal-torus transfer theorem** — existentially produces a second
   maximal torus with common Lie algebra and common image in `AUT^{ss}`.
3. **SGA 3 ordered-root-product / common-big-cell theorem** — indexed by the
   actual recovered represented torus and normalized root factors.
4. **Fibrewise extensionality over the reduced base.**
5. **Smooth square-zero lifting** of an actual projected Lie element.
6. **Maximal-torus transition theorem** for one nilpotent layer.  This remains
   the decisive exact boundary in the second AE.3 step.
7. **Affine-group descent/effectivity** — indexed by the actual equalizer
   algebra, local affine groups, pairwise overlap identifications, and cocycle.
8. **Smoothness descent** for the effectivized affine group.
9. **Reductivity descent** for the effectivized affine group.
10. **Closure minimality and flat generic-density** for the actual represented
    descended group.

## Source-specific inputs still requiring instantiation

- the actual projector-defined special-fibre groups, natural maps to
  `AUT^{ss}`, standard root-`sl₂` data, and dimension calculation;
- the adapter from those actual tori to the already formalized easy- and
  mixed-range torus-recovery structures;
- the adapter from actual normalized-root recovery to the geometric big-cell
  factors;
- the actual nilpotent filtration, invariance statements, smooth group points,
  and one-layer maximal-torus transitions;
- the local quotient-cover affine groups and the case-specific overlap
  isomorphisms in the concrete Vasiu situation;
- the represented generic group, its integral embedding, and the concrete
  schematic closure.

## Load-bearing chain

```text
corrected case evidence
  → (semisimple case: AUTss reduced equality + nilpotent alignment)
  → actual diagram overlap compatibility
  → local affine-group descent data on the equalizer algebra
  → affine-group effectivity
  → smooth reductive descended group
  → represented image = schematic closure
  → MoonenClaim592Corrected.
```

At source level, removing `overlapEvidence` from
`AE3CorrectedGlobalClosureData` makes `localData_of_overlap`, effectivity,
descent, and closure data impossible to construct.
