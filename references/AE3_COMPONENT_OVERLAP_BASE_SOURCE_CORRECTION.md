# Corrected AE.3: component and overlap **base** source correction

Date: 2026-08-10.  Toolchain `leanprover/lean4:v4.28.0`, Mathlib as pinned in
`lake-manifest.json`.

This document is **audit and status retraction only**.  No Lean object was
rebased, no group was migrated and no coordinate algebra was moved in the round
that produced it.  The only Lean edits are governance metadata (one new census
status string and the reason payload of one census attribute); the mathematics
and the public interfaces are untouched.

---

## 0. What is being retracted

`AE3_PAIRWISE_OVERLAP_GROUP_BASE_AUDIT.md` §1 concluded:

> **The overlap base is `D.R`, and the source package distinguishes no other
> overlap base.**

The *evidence* offered for that conclusion was entirely internal:

* every coordinate-algebra field of `VasiuICM.VasiuAE3ActualSourceData` is an
  `R`-algebra;
* every restriction map is an `R`-algebra map;
* `quotientIdeal : Index → Ideal R` is declared but never consumed.

That is an accurate description of the **formal package**.  It is not evidence
about **Vasiu's source**.  Read as a source claim it inverts the direction of
the audit: it infers the source base from the formalization instead of checking
the formalization against the source.  The correct reading of the same three
observations is:

```text
the quotient-base geometry of Vasiu §4.3.6(3) has not yet been encoded at all,
which is exactly why every algebra in the package sits over the single ring R.
```

The conclusion is therefore **superseded**.  Source fidelity requires
component bases `R/I_i` and pairwise overlap bases `R/(I_i + I_j)`.

---

## 1. The source geometry of §4.3.6(3)

### 1.1 Availability of the primary text

Following this repository's standing source-fidelity policy (`SOURCE_LEDGER.md`,
Gate G9), nothing below is claimed as *verbatim* primary text held in this
repository.  The primary text of Vasiu, *Integral canonical models of Shimura
varieties of preabelian type* (`arXiv-math0307098v1`), §4.3.6(3) is **not**
present here.  What is available and used is:

* the mathematical content of the §4.3.6(3) paragraphs as recovered and recorded
  in `VA2_4363_AMALGAMATED_SUM_SOURCE_AUDIT.md` (the "amalgamated sum"
  paragraph) and `AE3_AUTSS_SPECIAL_FIBRE_SOURCE_AUDIT.md` (the "So to end the
  proof…" correction paragraph);
* the notation and the four paragraph-openers named in the corrective task
  (`Let {I_i} …`, `We start showing that the pull backs …`,
  `Let R_12 := R/I_1+I_2 …`, and the final amalgamated-sum paragraph).

Every ring named below is therefore recorded as **checked paraphrase**, in the
sense of Gate G9, not as a quotation.

### 1.2 The data

The paragraph beginning `Let {I_i} …` introduces a finite family of ideals of
the strictly henselian local base `R`:

```text
I_1, …, I_r ⊂ R
each I_i is an intersection of codimension-zero primes of R
⋂_{i=1}^r I_i = 0
```

(the codimension-zero-prime condition is also recorded, independently of this
round, in `SCHEMATIC_CLOSURE_FEASIBILITY_CORRECTION.md` §2, which lists
"quotients `R/I_i` by intersections of codimension-zero primes" among the bases
of §4.3.6 3) / §4.3.7 3)–5')).

Over each quotient there is a **local reductive closure**

```text
H'_i  a reductive group over  R/I_i,
```

the schematic closure over `R/I_i` of the generic subgroup inside
`GL(M ⊗_R R/I_i)`.

### 1.3 The three bases, as the source uses them

For two components (the induction reduces to `r = 2`) the source sets

```text
R_12 := R/(I_1 + I_2)
```

and compares the two base changes

```text
H'_1 ×_{R/I_1} R_12      and      H'_2 ×_{R/I_2} R_12.
```

The paragraph beginning `We start showing that the pull backs …` proves that the
two agree after passing to the **reduced** scheme

```text
Spec(R_12)_red,
```

and the subsequent torus / nilpotent-thickening argument upgrades this to
equality over all of `R_12`, using `N := nilradical(R_12)` with `N^n = 0`.
The final paragraph glues `H'_1` and `H'_2` along this common group over `R_12`
into an amalgamated sum over `R`, identified with the split form `H''_R` and
then with `H'_R`.

So the source table is:

| source object | source base |
| --- | --- |
| component (local) reductive closure `H'_i` | `R/I_i` |
| pairwise overlap comparison `H'_i ×_{R/I_i} R_ij = H'_j ×_{R/I_j} R_ij` | `R/(I_i + I_j)` |
| first step of the comparison | `(R/(I_i + I_j))_red`, i.e. `Spec(R_ij)_red` |
| nilpotent thickening | `N = nilradical(R/(I_i+I_j))`, `N^n = 0` |
| amalgamated sum / descended group `H'_R` | `R` |

Recorded in the compact form requested:

```text
component base i     = R/I_i
pairwise overlap     = R/(I_i + I_j)
reduced overlap      = (R/(I_i + I_j))_red
```

The base changes used here are the canonical ones: `I_i ⊆ I_i + I_j`, so
`R/I_i ↠ R/(I_i + I_j)` is a surjective ring map and
`H'_i ×_{R/I_i} R/(I_i+I_j)` is an ordinary base change.

### 1.4 Triple overlaps: a formalization choice, not a quoted definition

The recovered §4.3.6(3) argument reduces to `r = 2` by induction and, at that
point, introduces **only** `R_12`.  It does not introduce a triple-overlap ring.

The formal development, by contrast, realizes the descent as a finite affine
descent along the quotient cover determined by `⋂ I_i = 0`
(`VasiuICM.FiniteAffineAmalgamDiagram`, `RequestProject/Conditional/AffineAmalgamatedGroup.lean`),
whose equalizer/cocycle formulation needs triple overlaps.  The base-faithful
ring for that layer is

```text
R/(I_i + I_j + I_k),
```

because the pairwise-to-triple maps must again be the canonical surjections
`R/(I_i+I_j) ↠ R/(I_i+I_j+I_k)`, matching how the pairwise base was obtained
from the component bases.

> **Explicit disclosure.**  `R/(I_i+I_j+I_k)` is a *descent formalization
> choice inferred from the component geometry*, not a definition quoted from
> Vasiu §4.3.6(3).  The source states the cocycle-free two-component case; the
> triple layer exists because the formal proof is organized as a finite
> equalizer rather than as an induction on `r`.

---

## 2. The `I_i ∩ I_j` sentence — flagged, not repaired

The source (in the paragraph preceding the `R_12` computation, i.e. the `IND`
step) also speaks of the pullbacks to

```text
Spec(R/(I_i ∩ I_j))
```

coinciding.

As written this sentence requires interpretation, and the difficulty is a
direction-of-arrows difficulty, not a matter of taste:

```text
I_i ∩ I_j ⊆ I_i         gives      R/(I_i ∩ I_j) ↠ R/I_i
I_i        ⊆ I_i + I_j  gives      R/I_i         ↠ R/(I_i + I_j)
```

so `Spec(R/I_i)` is a *closed subscheme of* `Spec(R/(I_i ∩ I_j))`, and there is
in general **no** ring map `R/I_i → R/(I_i ∩ I_j)` along which `H'_i` could be
based changed.  "The pullback of `H'_i` to `Spec(R/(I_i ∩ I_j))`" is therefore
not an ordinary base change of `H'_i`; it would have to mean something else
(e.g. a statement about the schematic closures over the larger base, or a
descent statement, or a slip for `I_i + I_j`).

Recorded status:

```text
source wording requiring interpretation / likely typographical issue;
the actual proof immediately works over R/(I_i + I_j), where the base-change
maps are canonical.
```

Consequences adopted for this project:

1. No architecture is to be built around the intersection sentence until its
   exact meaning is resolved against the primary text.
2. The corrective migration (Prompts 1–4) uses `R/(I_i + I_j)`, which is the
   ring the source itself computes with two paragraphs later (`R_12`).
3. The intersection sentence is **not** silently repaired, rewritten or deleted
   anywhere in the repository; it is recorded here as an open source-reading
   question.
4. `⋂_i I_i = 0` is a different statement and is *not* affected by this flag:
   it is a hypothesis on the family, used to make the quotient family a cover,
   and it involves no base-change map.

---

## 3. Reclassification of the current formal layer

The following objects are **structurally real** — they are actual Mathlib rings,
algebras, Hopf algebras, affine groups and closed subgroups, not bare types —
but they sit over the **wrong base** for the source they are named after.  Being
a real ring is not evidence of being the right ring.

| object | file | old status | new status | reason |
| --- | --- | --- | --- | --- |
| `VasiuAE3ActualSourceData.quotientIdeal` | `Conditional/VasiuAE3ActualSourceData.lean` | `TYPE_EXACT` | `STRUCTURALLY_REAL_BUT_WRONG_BASE` | an actual `Ideal R`, but nothing requires it to be an intersection of codimension-zero primes, nothing requires `⋂_i I_i = ⊥`, and it is consumed nowhere; an arbitrary ideal is not a source-exact `I_i` |
| `VasiuAE3ActualSourceData.LocalCoordinateAlgebra` (+ `localCommRing`, `localAlgebra`) | same | `TYPE_EXACT` | `STRUCTURALLY_REAL_BUT_WRONG_BASE` | the primary scalar ring is `R`; the source's local chart algebra is an algebra over `R/I_i` |
| `VasiuAE3ActualSourceData.LocalReductiveClosureGroup` (+ `localGroupCoordEquiv`) | same | `TYPE_EXACT` (migrated) | `STRUCTURALLY_REAL_BUT_WRONG_BASE` | an actual `AffineGroupHopf.{u,u} R`; Vasiu's `H'_i` is a reductive group over `R/I_i`, and `localGroupCoordEquiv` is an `R`-algebra equivalence where an `R/I_i`-algebra equivalence is required |
| `VasiuAE3ActualSourceData.OverlapCoordinateAlgebra` (+ `overlapCommRing`, `overlapAlgebra`, `restrictLeft`, `restrictRight`) | same | `TYPE_EXACT` | `STRUCTURALLY_REAL_BUT_WRONG_BASE` | the overlap chart algebra must be an algebra over `R/(I_i+I_j)`, and the restrictions must be algebra maps over the canonical quotient maps, not two `R`-algebra maps |
| `VasiuAE3ActualSourceData.TripleOverlapCoordinateAlgebra` (+ `tripleCommRing`, `tripleAlgebra`, `overlapToTripleLeft/Right`) | same | `TYPE_EXACT` | `STRUCTURALLY_REAL_BUT_WRONG_BASE` | same defect one level up, with `R/(I_i+I_j+I_k)` (a disclosed descent choice, §1.4) |
| `AE3ActualPairwiseOverlap.ambientGroup` | same | `TYPE_EXACT` (migrated) | `STRUCTURALLY_REAL_BUT_WRONG_BASE` | an actual affine group, but over `D.R` and *caller-selected*; the source object is the base change of the global ambient `GL(M)` to `R/(I_i+I_j)` |
| `VasiuAE3ActualSourceData.nilradical`, `nilpotenceExponent`, `nilradical_nilpotent` | same | `TYPE_EXACT` | `STRUCTURALLY_REAL_BUT_WRONG_BASE` | the source's nilpotent thickening is `N = nilradical(R_12)` with `N^n = 0` over the *overlap* ring, not an ideal of the global `R` (this is the subject of Corrective Prompt 5) |

**Not reclassified, and not to be reverted.**  The migration of `leftGroup` and
`rightGroup` from `Set` of a bare type to
`ambientGroup.ClosedSubgroup` (actual Hopf ideals of an actual coordinate Hopf
algebra) is a genuine and retained improvement, as are the derived results
`leftIdeal_eq_rightIdeal`, `eq_of_ideal_eq`,
`leftGroupAffine_eq_rightGroupAffine`, `coordBialgEquivOfEq` and
`points_eq_of_eq`.  Their *base* is wrong; their *shape* is right.  The
corrective prompts preserve the shape and repair the base.

### 3.1 Census vocabulary

`STRUCTURALLY_REAL_BUT_WRONG_BASE` has been added to
`Moonenv.sourceTypeStatuses` (`RequestProject/Audit/Attributes.lean`) and to the
classification vocabulary of `GLOBAL_SOURCE_TYPE_CENSUS.md` §1.1, with meaning:

> the Lean object is an actual mathematical object of the right kind (ring,
> algebra, Hopf algebra, affine group, closed subgroup), but it lives over a
> base ring/scheme that the source does not use for it, so its type cannot
> denote the source object.

In the severity ordering it sits between `TYPE_FAITHFUL_BLUEPRINT` and
`SOURCE_INDEXED_BUT_UNDER_TYPED`: the objects are more structured than an
under-typed carrier, but the defect is a genuine denotation failure and not a
disclosed external blueprint.

The **governing** status of `VasiuICM.VasiuAE3ActualSourceData` remains
`SOURCE_INDEXED_BUT_UNDER_TYPED`, since the `AUT^{ss}` layer (a bare type with a
caller-chosen `Group` instance and a bare function action) is still the worst
field; only its reason payload was extended to name the wrong-base defect.

---

## 4. What the corrective migration must produce

Recorded here so that later rounds can be checked against a fixed target, and
so that no round can declare success by making objects *algebraic* while leaving
them over `R`:

1. `ComponentBase D i := D.R ⧸ D.quotientIdeal i`, with the canonical quotient
   map, plus actual source hypotheses on `quotientIdeal` (`⋂_i I_i = ⊥`; the
   codimension-zero-prime condition as a narrowly named, actually-consumed
   external condition if Krull-dimension infrastructure is unavailable).
2. `overlapIdeal D i j := D.quotientIdeal i ⊔ D.quotientIdeal j` and
   `OverlapBase D i j := D.R ⧸ overlapIdeal D i j`, with **constructed**
   canonical maps `ComponentBase D i →ₐ[D.R] OverlapBase D i j` and likewise for
   `j`, commutativity of `overlapIdeal`, and the symmetry `AlgEquiv`.
3. `TripleOverlapBase D i j k` with all canonical component/pairwise-to-triple
   maps and their commuting triangles.
4. An anti-vacuity witness: a concrete commutative ring with two ideals for
   which `R/I_1`, `R/I_2`, `R/(I_1+I_2)` are pairwise non-isomorphic, preventing
   silent collapse back to one base.
5. `LocalReductiveClosureGroup i` over `ComponentBase D i` — preferably as a
   `ClosedSubgroup` of `D.AmbientGroup.baseChange (ComponentBase D i)`, else an
   affine group with a Hopf **closed immersion** (never a bare group hom).
6. `leftGroup`, `rightGroup : (overlapAmbientGroup D i j).ClosedSubgroup` with
   `overlapAmbientGroup D i j := D.AmbientGroup.baseChange (OverlapBase D i j)`,
   the two groups being *constructed base changes* of the component groups
   rather than caller-selected subgroups.
7. Overlap and triple coordinate algebras over `OverlapBase` /
   `TripleOverlapBase`, with restrictions formulated by scalar tower /
   restriction of scalars, and the cocycle commuting after actual base change.
8. Only then: the reduced-overlap layer over `nilradical (OverlapBase D i j)`,
   replacing the global `nilradical : Ideal D.R`.

No endpoint may be strengthened in the course of any of this: the three
corrected-AE.3 cases must still conclude exactly `leftGroup = rightGroup`, now
over `R/(I_i+I_j)`.

---

## 5. Documents updated by this retraction

* `AE3_PAIRWISE_OVERLAP_GROUP_BASE_AUDIT.md` — §1 conclusion marked superseded.
* `AE3_PAIRWISE_OVERLAP_GROUP_MIGRATION_REPORT.md` — dated correction appended.
* `GLOBAL_SOURCE_TYPE_CENSUS.md` — §1.1 vocabulary extended; §10 field statuses
  corrected.
* `PROJECT_STATUS.md` — dated correction recorded.
* `RequestProject/Audit/Attributes.lean` — new permitted status string.
* `RequestProject/Audit/SourceTypeCensus.lean` — reason payload extended.

No older text was rewritten or deleted; every superseded statement is kept and
marked.
