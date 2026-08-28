# Architecture inversion, cluster 5 — next-step selection

Inputs: `AFFINE_GROUP_HOPF_API_AUDIT.md`,
`AFFINE_GROUP_HOPF_FOUNDATION_REPORT.md`, `AFFINE_GROUP_POINTS_REPORT.md`,
`AE3_HOPF_REPRESENTABILITY_MIGRATION_AUDIT.md`,
`AE3_HOPF_REPRESENTABILITY_PILOT_REPORT.md`,
`HOPF_IDEAL_AND_CLOSED_SUBGROUP_FEASIBILITY.md`.

## State at the end of this round

* There is one concrete reusable mathematical type for finite-type affine
  groups over an arbitrary commutative base: `VasiuICM.AffineGroupHopf k`, a
  commutative finite-type Hopf `k`-algebra, with contravariant morphisms.
* Its groups of points are **derived**: `G.Points A` carries a proved `Group`
  instance built from coassociativity, the counit laws and the antipode laws,
  is functorial in `A` and in `G`, and is nontrivial on a genuine example
  (`𝔾ₘ` over `ℚ`, with an explicit point `≠ 1`).
* One AE.3 layer has been tied to its coordinate Hopf algebra in a pilot: local
  charts are `AffineGroupHopf R` objects, the compatible-family equalizer is a
  real subalgebra, and the counit and antipode are **proved** to descend to it.
  The two things that do not descend formally — a compatible `HopfAlgebra R E`
  (i.e. the comultiplication, an exactness/flatness statement) and
  `Algebra.FiniteType R E` — are named and taken as explicit inputs, not
  assumed.
* Target H stays closed: `0 unsuppressed errors / 0 unsuppressed warnings /
  113 informational findings`. No suppression was added this round.

## Options

**A. implement Hopf ideals / closed subgroups next.**

**B. first migrate more affine groups to the Hopf carrier** (HodgeCoverTheory,
DerivedCentreGeometry, the public AE.3 diagram).

**C. blocked on a deeper base-change/flatness theorem.**

## Correction (this round): the cluster splits into 5A and 5B

The §4 flat-closure discussion of `HOPF_IDEAL_AND_CLOSED_SUBGROUP_FEASIBILITY.md`
contained a false implication,

```text
R integral + quotient torsion-free  ⇒  quotient flat.        (FALSE)
```

Torsion-free implies flat over a Prüfer domain (in particular a PID or a DVR),
not over the general noetherian local integral rings of Vasiu §4.3.6 3) /
§4.3.7 3)–5').  The correct statement is:

```text
For the schematic closure of a generic-fibre subgroup, contraction of the
generic ideal gives a quotient that injects into its generic fibre and is
therefore torsion-free over a domain; this does not imply flatness over the
general bases in Vasiu §4.3.6–4.3.7.
```

Vasiu's own warning, §4.3.7 3):

```text
The Zariski closure need not be a group subscheme.
If it is flat, it is a group subscheme.
To prove it reductive one must establish flatness and reductivity of fibres.
```

(and he obtains flatness *from* fibre reductivity by a tangent-space argument,
never from torsion-freeness).  The full correction is
`SCHEMATIC_CLOSURE_FEASIBILITY_CORRECTION.md`.  Consequently the old cluster 5
is split:

### Cluster 5A — **selected, implementable**

```text
Hopf ideals and ordinary closed subgroups of an already-defined affine group.
```

Concretely: the generic `HopfIdeal` library, the quotient Hopf algebra, the
generic `ClosedSubgroup` library, and the kernel/intersection constructions.
None of these mentions a generic fibre, a contraction or flatness, so none of
them is affected by the error.

### Cluster 5B — **deferred, a later source theorem**

```text
schematic/flat closure of a generic-fibre subgroup over Vasiu's base.
```

It requires, as separate theorems:

* Hopf-ideal contraction/descent — the comultiplication condition does *not*
  contract formally (the counit and antipode conditions do); it is equivalent to
  a denominator-saturation statement for `(A/I) ⊗_R (A/I)`;
* flatness of the closure — a separate requirement, per §4.3.7 3);
* compatibility with the generic fibre;
* Vasiu's fibre-reductivity argument and the minimality of the closure.

**5B is not mechanical.**  It is the mathematics of §4.3.7, not a transport
along a surjection, and no public AE.3 closure migration may be attempted on
the strength of the cheap route.

## Selection: **A (now 5A) — implement Hopf ideals and closed subgroups next**

Reasons, in order of weight.

1. **It removes the highest-severity remaining type defect.**
   `SchematicClosure : Set AmbientGL` is the object the corrected AE.3 endpoint
   ultimately talks about, and today the endpoint's conclusion is an
   antisymmetry of two *assumed* subset inclusions. No amount of migration (B)
   touches this: migrating a group to `AffineGroupHopf` still leaves its closed
   subgroups untyped, because there is no closed-subgroup notion to migrate
   them to.

2. **It acquires no new obstruction.** The AE.3 pilot ran into finite-type
   descent because an equalizer of finite-type algebras need not be finite
   type. The quotient construction has the opposite behaviour: a quotient of a
   finite-type algebra *is* finite type (`Algebra.FiniteType.of_surjective`),
   so `ClosedSubgroup.toAffineGroupHopf` lands in `AffineGroupHopf` with no
   side condition and no weakening of the carrier.

3. **Nothing in it is blocked**, which rules out C. The feasibility audit
   confirms that Mathlib has no Hopf ideals, no coideals, no quotient
   coalgebra/bialgebra instances, no `BialgHom.ker` and no affine group
   schemes — but it also confirms that every *tool* needed to build them is
   present and was probe-elaborated in the pinned environment: `Ideal`,
   `Ideal.Quotient.mkₐ/liftₐ`, the `Algebra k (A ⧸ I)` instance,
   `Ideal.Quotient.mk_surjective`, `TensorProduct.map_surjective`,
   `Submodule.restrictScalars` for the `k`-linear subtype, and the tensor
   right-exactness file. The construction is a sequence of
   "check after a surjection" transports, one per Hopf axiom.

4. **B is cheaper *after* A, not before.** Every group one would migrate under
   B immediately wants kernels, intersections and closed subgroups; migrating
   first would force a second pass over the same modules. B also has a large
   blast radius (the public AE.3 diagram and its Claim 5.9.2 consumers),
   whereas A is purely additive: a new `Concrete/` module that nothing existing
   depends on until it is adopted.

5. **A is independently checkable.** `augmentationIdeal_isHopfIdeal` and
   `mem_kernel_points_iff` are anti-vacuity tests with real content, in the
   same style as `exists_ne_one_points_multiplicativeGroup`; they can be
   proved on the `𝔾ₘ` example already in the repository.

### Recommended slice for the next round

Only §3.1–§3.3 and §3.5 of `HOPF_IDEAL_AND_CLOSED_SUBGROUP_FEASIBILITY.md`:

1. `HopfIdeal` with the probe-verified field shapes (and a check of whether
   `antipode_mem` is redundant, as `bialgHom_comp_antipode` made an antipode
   field redundant on morphisms);
2. the quotient `HopfAlgebra` and `mkBialgHom`;
3. `ClosedSubgroup`, `toAffineGroupHopf` (finite type free), `inclusion`, and
   injectivity of `Points`;
4. the augmentation ideal, `kernel`, and `mem_kernel_points_iff`;
5. anti-vacuity on `𝔾ₘ`: the augmentation ideal is a Hopf ideal, and `μ_n ⊆ 𝔾ₘ`
   as a closed subgroup if it comes cheaply.

Explicitly **out of scope** for that round: everything in cluster 5B — the
flat-closure statements §4.4(a₁),(b),(d),(e), the Hopf-ideal contraction, the
minimality theorem, and any migration of the public AE.3 diagram.

## What remains open regardless

* Closed-subgroup / schematic-closure geometry (this selection).
* Finite-type and comultiplication descent for the AE.3 equalizer (named in
  the pilot report; genuine external theorems).
* The residual preabelian scheme-theoretic layer.
* No actual Shimura-theoretic instance has been constructed, so Target M
  remains open.
