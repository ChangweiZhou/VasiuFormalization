# Post-public-AE.3 hostile audit

Date: 2026-08-10.  Scope: inspection only.  **No implementation was performed in
this run**; nothing listed below was repaired.  The purpose is to record, after
the public corrected-AE.3 affine-descent and schematic-closure migration, which
signatures are still under-typed, and in what order the next Target-O clusters
should be attacked.

The migrated layer itself is reported in
`PUBLIC_AE3_SCHEMATIC_CLOSURE_MIGRATION_REPORT.md`.  Its honest status: the
outer affine-descent/closure layer now uses actual `AffineGroupHopf` objects,
actual `HopfIdeal` closed subgroups, the constructed generic fibre and the
contracted closure ideal, and the closure equality is a theorem *relative to*
supplied flatness and generic-fibre data.  That does not make the inner AE.3
objects typed, and it does not make flat closure or reductivity first-principles
results.

---

## 1. Still under-typed, in priority order

### P0 — the `R₀` / `R` / `K` source-role conflation (added 2026-08-12; now ahead of P1)

Files: `RequestProject/Conditional/VasiuAE3ActualSourceData.lean`,
`RequestProject/Conditional/AffineAmalgamatedGroup.lean`,
`RequestProject/Audit/TrivialAE3Model.lean`.

With Vasiu's primary text now quotable (`Va3_src/Va3_2003.tex`, from the
archive `arXiv-math0307098v1.gz` already in the repository), §4.3.6(3) reads:
`R` is a **noetherian, reduced, faithfully flat, local `O`-algebra** and the
strict henselization of a **noetherian integral local subalgebra `R₀ ⊆ R`**,
carrying ideals `I_i` that are intersections of codimension-zero primes with
`⋂ I_i = 0`.  The public package asserts `IsDomain R` **and**
`IsFractionRing R K`; the second forces the first even if the first is deleted.
The two demands — `R` a domain, and `R` with several codimension-zero
components — are incompatible, as the repository's own audit theorem
`QuotientBaseGeometry.IsCodimensionZeroComponentIdeal.eq_bot_or_eq_top` shows.

Why P0 rather than P1: the pairwise-overlap repair (P1) and the local-closure
rebase both need component bases `R/I_i` that are nontrivial, which the current
`IsDomain R` forbids.  The role split must therefore happen first.  Route A is
selected in `AE3_R0_R_GENERIC_ROLE_AUDIT.md` §7: the integral generic-fibre and
contraction layer (`GenericFibreSubgroupData`, `GenericFibreLocalization`,
`FlatSchematicClosureTarget`) is honest mathematics over a domain and moves to
`R₀` with `K₀ = Frac(R₀)` (§4.3.7(3) verbatim); the component/overlap geometry
stays over the reduced `R`.

Two further role errors recorded by the same audit, to be handled in the same
programme and **not** to be claimed as repaired by it:

* the source's generic fibre in §4.3.4–§4.3.6(3) is inversion of the
  uniformizer `π` of a discrete valuation ring `O` (`R[1/π]`, `R₀[1/π]`,
  `(R/I_i)[1/π]`), not a fraction field; `O`, `π`, `ψ` and `GSp(M,ψ)` are absent
  from the formalization, and the source's own letter `K` denotes `Frac(O)`;
* `nilradical : Ideal R` with `nilradical ^ n = ⊥` is on the wrong ring: the
  source's nilpotent ideal `N` is the nilradical of `R₁₂ = R/(I₁+I₂)`, and over
  the source's reduced `R` the field as typed is degenerate.

### P1 — `VasiuICM.AE3ActualPairwiseOverlap` (previously highest priority)

File: `RequestProject/Conditional/VasiuAE3ActualSourceData.lean`.

```lean
AmbientRepresentedGroup : Type u
leftGroup  : Set AmbientRepresentedGroup
rightGroup : Set AmbientRepresentedGroup
ReducedAmbientGroup : Type u
leftReducedGroup  : Set ReducedAmbientGroup
rightReducedGroup : Set ReducedAmbientGroup
reduction : AmbientRepresentedGroup → ReducedAmbientGroup
Torus : Type u ; leftTorus, rightTorus : Set Torus
LieAmbient : Type u ; leftTorusLie, rightTorusLie : Set LieAmbient
RootSubgroup : Root → Type u
leftRootSubgroup, rightRootSubgroup : ∀ α, Set (RootSubgroup α)
```

These are **set-level proxies**: bare ambient types with chosen subsets, a bare
`reduction` function in place of special-fibre reduction, and "tori" and "root
subgroups" that are subsets of unrelated bare types.  Every AE.3 case-evidence
conclusion (`overlapEquality`, `reducedEquality`, `nilpotentAlignment`) is an
equality of two such subsets, so what the three-case analysis actually produces
is set equality, not equality of group schemes.

Why P1: it is directly inside the layer just migrated.  The outer descent now
consumes actual affine groups while the overlap data feeding it are still sets,
which is the largest remaining semantic discontinuity in the corrected-AE.3
cone.  The concrete affine-group infrastructure needed for the repair already
exists (`AffineGroupHopf`, `HopfIdeal`, `ClosedSubgroup`, base change), so
`leftGroup`/`rightGroup` can plausibly become two `ambient.ClosedSubgroup`
values and `overlapEquality` an equality of Hopf ideals or a `≃ₐc` of the
quotients.

Blockers: the reduced/special-fibre layer needs base change to a residue field
(available) plus a notion of the reduced closed subscheme (not available); tori
and root subgroups need diagonalizable subgroups and root data (not available).
A staged repair — groups first, reduction second, tori/roots last — is
realistic.

### P2 — `AUT^{ss}` in `VasiuICM.VasiuAE3ActualSourceData`

```lean
AUTss : Type u
groupAUTss : Group AUTss
autssActionOnProjectorLie : AUTss → ProjectorLie → ProjectorLie
```

`AUT^{ss}` is a group scheme acting on a Lie algebra.  Here it is a bare type
with a caller-chosen `Group` structure and a bare function action — not even a
`MulAction`, let alone an action by Lie-algebra automorphisms or a morphism of
group schemes.  The same shape recurs in
`RequestProject/Conditional/AE3AUTssSpecialFibre.lean`.

Why P2: it is the governing defect of the source package's census status, and it
is the last non-typed field group of that package after the ambient-group and
local-group migrations.  The minimal honest step (an actual `MulAction` by
`ProjectorLie`-linear automorphisms, or better a morphism of affine groups into
the automorphism group scheme of the projector Lie submodule) does not need any
missing Mathlib theory, only the automorphism-group-scheme construction.

### P3 — `VasiuICM.DerivedCentreGeometry`

File: `RequestProject/Conditional/DerivedCentreReductivity.lean`.

```lean
GroupScheme : Type uG
Morphism : GroupScheme → GroupScheme → Type uG
Reductive, Proper, FibrewiseClosedImmersion, FiniteClosedImmersion,
SameGenericImage, Isomorphism, IsCentralQuotient, … : caller-chosen predicates
product, quotient : caller-chosen operations
```

Every notion of Vasiu Lemma 3.1.6 is a caller-chosen predicate or operation on
an arbitrary type; in particular `Isomorphism f` need not imply that `f` is
invertible.  The affine-group layer built for AE.3 can already replace
`GroupScheme`/`Morphism`/`product` by `AffineGroupHopf`, `AffineGroupHopf.Hom`
and the tensor-product group, and `Isomorphism` by an actual `≃ₐc`; the quotient
by a central subgroup and `Reductive` remain genuinely missing mathematics.

Why P3 rather than P1: it is a separate endpoint cone (Problem 5.9.4), so the
work does not unblock the AE.3 cone, but a large fraction of it is now
mechanical given the affine-group layer.

### P4 — `VasiuICM.HodgeCoverTheory`

File: `RequestProject/Conditional/HodgeCoverTheory.lean`.  `ShimuraDatum` is an
arbitrary type; `AdjointGroup`/`DerivedGroup` are operations on bare
`Type u` + `Group`, i.e. on abstract groups of points, and
`IsIsogeny`/`IsCentralExtension` are predicates on `G →* H` for such groups,
which cannot determine an isogeny of ℚ-groups (SL₂ → PGL₂ on ℚ-points is neither
surjective nor of finite kernel).  Already repaired parts: the reflex-field
codomain and compositum, the good-lattice notion, perfect alternation.

Why P4: repairing it requires a carrier for algebraic groups over ℚ and their
functor of points at the level of ℚ-algebras — the "algebraic-group carrier"
cluster.  That is a large, self-contained prerequisite; the affine-group Hopf
layer is the natural starting point but the Shimura-datum side has no
formalizable substitute yet.

### P5 — `VasiuICM.CorrectedPreabelianSourceData`

File: `RequestProject/Conditional/PreabelianCorrectedPassage.lean`.  Carriers
`SourceNormalization`, `TargetNormalization`, `FiniteLevel`,
`LowerIntegralModel` are arbitrary types with no scheme, normalization or model
structure, so `IsProEtale…`, `IsRegularFormallySmooth`, `Has…ExtensionProperty`
and `Is…IntegralCanonicalModel` are detached predicates; several identification
fields are bare `Prop`s stored with their own witnesses.

Why P5 (last): it is downstream of P4 and of scheme-theoretic infrastructure
(normalizations, pro-étale covers, integral canonical models) that the pinned
Mathlib does not provide at all.  Attempting it before the carrier clusters
would produce another blueprint.

## 2. Not defects, recorded to prevent re-litigation

* `LocalAffineGroupDescentData.localCoordEquiv` and
  `AffineGroupDescentEffectivity.coordinateEquiv` are `AlgEquiv`, not
  `BialgEquiv`, by necessity: their left-hand sides live in a diagram typed at
  the algebra level (`D.Local i`, `D.Equalizer`) and carry no coalgebra
  structure to compare with.  The Hopf structure sits on the affine-group side.
* `QuotientCoverDescentTheorems.IsSmoothAffineGroup` /
  `IsReductiveAffineGroup` are still caller-supplied predicates.  That is the
  disclosed external boundary, not an under-typing of the carrier: their
  arguments are actual `AffineGroupHopf` values.
* `GenericIdealRadicalityHypothesis` is deliberately weaker than reductivity and
  is now named accordingly; see
  `PUBLIC_AE3_SCHEMATIC_CLOSURE_MIGRATION_REPORT.md` §6.

## 3. Target status after this run

```text
Target H (repository hygiene):  closed
Target O (source-type fidelity): open — P1…P5 above
Target M (actual instantiation): open
```
