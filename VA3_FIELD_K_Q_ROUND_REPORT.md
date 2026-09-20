# Round report: Va3 6.2.3's fields `K` and `Q` at the corrected modular production

Date: 2026-09-13 (following the "actual production" round recorded in
`ACTUAL_PRODUCTION_CI_ROUND_REPORT.md`).

## What the frontier asked for

`CURRENT_FRONTIER.md` (revision 5.22) listed as its next item:

> Va3 6.2.3's field `K` (`I.BaseChangeCompatibility`) at the corrected datum;
> then `Q`, `H`, `R`, … .

## What this round closed

New module: `RequestProject/Vasiu/StandardModularVa3BaseChangeCompatibility.lean`.

### Field `K` — the two clauses separated, one proved, the other reduced

`Va3SourceIntegralComponent.BaseChangeCompatibility` has two clauses.

1. **`genericSemilinearMap_eq` is now a theorem at the modular indices.**
   * `Va3SourceIntegralComponent.genericSemilinearMap_one`: for an *arbitrary*
     transfer datum, Galois base and selected integral component, the clause
     holds at the identity Galois element.  Both sides are computed: the
     canonical scalar-extension automorphism at `1` is the identity of the
     fibre product, the transported generic action at `1` is the identity, and
     the two composites agree by the projection law of `twistedGenericFibreIso`
     together with the universal property of the generic fibre.
   * `Va3SourceIntegralComponent.genericSemilinearMap_eq_of_subsingleton`: hence
     the whole clause whenever Va3's Galois group is trivial.  At every modular
     index of this development the reflex fields all equal the computed field
     `ℚ` (`ModularCurveLiteralSemantics.reflexField_eq_rat`), so Va3's
     reflex-generated Galois extension is the target reflex base itself
     (`VasiuICM.trivialGaloisBase`) and the hypothesis is met.

2. **`targetAmbientMap_eq` is split into its two fibre-product coordinates, and
   the arithmetic-base coordinate is proved.**
   * `Va3SourceIntegralComponent.targetAmbientMap_struct`: the `Spec O_(v₂)`
     coordinate of the clause holds for *every* selected component.  The proof
     uses only the defining square of the generic fibre of `C''_p`, the
     compatibility square of Va3's arithmetic base map, the fact that
     `targetGenericToBaseChange` lies over the generic inclusion, and the two
     component identifications `comparison_iso_inv_struct` and `genericIso_over`.
   * `Va3SourceIntegralComponent.targetAmbientMap_eq_of_proj`: consequently the
     clause follows from its `M`-coordinate alone — the single equation saying
     that, on the generic fibre of `C''_p`, the Hodge-cover normalization
     `ν : 𝓜₁ → 𝓜` agrees with the component comparison followed by Deligne's
     generic Shimura functoriality morphism.
   * `Va3SourceIntegralComponent.baseChangeCompatibility_of_subsingleton_of_proj`
     packages 1 and 2.

At the corrected production datum this yields
`StandardModularActualProduction.ActualModularProductionInput.va3BaseChangeCompatibilityK`,
**field `K` with exactly one caller argument** (the `M`-coordinate naturality
equation), instead of the two opaque clauses of the structure.

**Why the remaining equation is not proved.**  It compares the generic-fibre
identification carried by the Hodge-cover integral canonical model with the one
carried by the base model along Deligne functoriality `[De2, Cor. 5.4]`.  Both
identifications are supplied by the integral-canonical-model property, which
does not pin them down individually, and pinned Mathlib has no canonical Shimura
varieties by which they could be compared.  It therefore stays an explicit,
narrowly stated source input — now a single equation in `𝓜` rather than an
equation into the fibre product `M_{O_(v₂)}`.

### Field `Q` — effective Galois descent over the trivial base

* `VasiuICM.trivialGaloisBase_effectiveDescent`: over the trivial
  reflex-generated Galois base the descent datum of a selected source component
  is effective, with the component itself as the descended object: the
  projection is the identity (a categorical quotient for the trivial action, by
  the universal property of `IsFiniteLevelQuotient`), and the base change along
  the identity arithmetic base map is the component again.
* `StandardModularActualProduction.ActualModularProductionInput.va3EffectiveGaloisComponentDescentQ`:
  **field `Q` at the corrected production datum**, whose only argument is the
  field `K` (which enters the descent datum).

This does *not* prove Va3's Galois descent in general: for a nontrivial Galois
group the source invokes Mumford's affine-orbit quotient theorem, which remains
untouched.  What is proved is that at the modular indices the descent step is
effective because the reflex extension is trivial — and that triviality is
itself a theorem of this development, not an assumption.

## Accounting

Va3 6.2.3 fields at the corrected modular production index:

* available: `E`, `A`, `C`, `I`, `hrestrict`, `hp2`, `SFF` (for a surjective
  cover model), **`K` (one equation)**, **`Q` (given `K`)**;
* still explicit: `H`, `R`, `P`, `N`, `T`, `G`, `V`, `F`.

`H` (Va3's prime-to-`p` component stabilizer `𝒽 ⊆ G₂(𝔸_f^p)` with its natural
Hecke action on the target generic Shimura variety, and Va3 Lemma 3.3.2's
transitivity) was examined and deliberately **not** constructed: the only way to
inhabit it with present infrastructure would be a trivial ambient group or a
trivial Hecke action, which would collapse the downstream quotient `R` and the
compact-level statements `G`, `V`, `F` exactly as the earlier collapsed-boundary
rounds were corrected for.  It is recorded here as requiring the canonical
Shimura Hecke action, which pinned Mathlib does not have.

## Soundness

All new endpoints depend only on `propext`, `Classical.choice`, `Quot.sound`;
the module contains no `sorry`, no `admit`, no custom axiom and no unsafe
declaration, and the whole library still builds.
