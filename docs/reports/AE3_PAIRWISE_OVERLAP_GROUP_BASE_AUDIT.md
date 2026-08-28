# Corrected AE.3: base audit for the pairwise-overlap closure groups

> **CORRECTION, 2026-08-10 — the §1 conclusion below is SUPERSEDED.**
>
> The previous statement "the overlap base is `D.R`" described the old formal
> package, not Vasiu's source.  Source fidelity requires quotient component
> bases `R/I_i` and pairwise overlap bases `R/(I_i+I_j)`.
>
> §1 correctly reports what the formal package does (every algebra is an
> `R`-algebra; `quotientIdeal` is unused), but it then infers the *source* base
> from the *formalization*.  The correct inference from those same observations
> is that the quotient-base geometry of Vasiu §4.3.6(3) had not been encoded at
> all.  Vasiu sets `R_12 := R/(I_1+I_2)` and compares
> `H'_1 ×_{R/I_1} R_12` with `H'_2 ×_{R/I_2} R_12`.
>
> §2–§4 are **not** retracted: the migration of `ambientGroup` to an actual
> affine group and of `leftGroup`/`rightGroup` to actual
> `ClosedSubgroup`s remains a genuine improvement and must not be reverted.
> Only their base ring is wrong.
>
> See `AE3_COMPONENT_OVERLAP_BASE_SOURCE_CORRECTION.md`.  Nothing below is
> rewritten or deleted.

Audit performed before migrating the two full overlap groups of
`VasiuICM.AE3ActualPairwiseOverlap` away from `Set` of a bare type.  The four
objects inspected are

* `VasiuICM.VasiuAE3ActualSourceData` (`RequestProject/Conditional/VasiuAE3ActualSourceData.lean`),
* `VasiuICM.AE3ActualPairwiseOverlap` (same file),
* `VasiuICM.FiniteAffineAmalgamDiagram` (`RequestProject/Conditional/AffineAmalgamatedGroup.lean`),
* `VasiuAE3ActualSourceData.OverlapCoordinateAlgebra` (same file as the source package).

## 1. Base ring

**The overlap base is `D.R`, and the source package distinguishes no other
overlap base.**  This was checked and not assumed from notation:

* `VasiuAE3ActualSourceData` carries exactly two rings below the fraction
  field: `R₀` (the noetherian integral local ring being strictly henselized)
  and `R` (its strict henselization, itself noetherian, integral and local),
  together with the fraction field `K` of `R` used only for the generic fibre.
* every coordinate-algebra field of the package is an `R`-algebra:
  `localAlgebra : ∀ i, Algebra R (LocalCoordinateAlgebra i)`,
  `overlapAlgebra : ∀ i j, Algebra R (OverlapCoordinateAlgebra i j)`,
  `tripleAlgebra : ∀ i j k, Algebra R (TripleOverlapCoordinateAlgebra i j k)`;
* every restriction map is an `R`-algebra map: `restrictLeft`, `restrictRight`,
  `overlapToTripleLeft`, `overlapToTripleRight`;
* the local closure groups are already actual affine groups over `R`:
  `LocalReductiveClosureGroup : Index → AffineGroupHopf.{u,u} R`;
* the diagram assembled from the package,
  `vasiuAE3FiniteAffineAmalgamDiagram`, sets `R := D.R`, and
  `FiniteAffineAmalgamDiagram` has a single base ring `R` shared by the local,
  overlap and triple-overlap algebras.

The only chart-indexed ideal datum in the package is
`quotientIdeal : Index → Ideal R`.  A search over `RequestProject` shows it is
declared and instantiated but never consumed: it is *not* used as the base of a
chart, of an overlap, or of any algebra in the package.  So there is no
"`R/(I_i + I_j)`-based" overlap layer in the current formalization that the
overlap groups could be required to live over; a migration to such a base would
also have to re-base the entire diagram, which is out of scope here and would
change the endpoint interfaces.

**Conclusion.** The overlap closure groups are to be affine groups over `D.R`,
i.e. `AffineGroupHopf.{u,u} D.R`.

## 2. Ambient represented group

Before this round: `AmbientRepresentedGroup : Type u`, a bare type with no
algebraic structure whatsoever.

After this round: `ambientGroup : AffineGroupHopf.{u,u} D.R`, an actual affine
group scheme of finite type over the overlap base, represented by its
coordinate Hopf algebra `O(ambientGroup)`.

## 3. Representation of each pulled-back local closure group

Before: `leftGroup rightGroup : Set AmbientRepresentedGroup`.

After: `leftGroup rightGroup : ambientGroup.ClosedSubgroup`, i.e. each is an
actual Hopf ideal of `O(ambientGroup)`
(`VasiuICM.AffineGroupHopf.ClosedSubgroup` is definitionally the datum of a
`VasiuICM.HopfIdeal`).  Consequently each side has:

* an underlying affine group `leftGroup.toAffineGroup = Spec O(ambientGroup)/I`,
* an inclusion morphism of affine groups `leftGroup.inclusion`,
* an injective map on `A`-points for **every** commutative `D.R`-algebra `A`
  (`ClosedSubgroup.inclusion_pointsMap_injective`),
* a subgroup of points `leftGroup.points A ≤ ambientGroup.Points A`.

The alternative "affine group plus a closed immersion into a common ambient
group" shape was considered.  In the pinned API a closed immersion of affine
groups is exactly a surjection of coordinate Hopf algebras, whose kernel is a
Hopf ideal, so it carries no information beyond the `ClosedSubgroup` datum
while making every downstream equality statement an equality over a
propositionally-varying carrier.  `ClosedSubgroup` is therefore the stronger
*usable* structure here and is what was implemented.

## 4. Relation to the two overlap coordinate algebras

Currently there is **no** link, and none was silently invented in this round:

* `D.OverlapCoordinateAlgebra i j` is a bare commutative `D.R`-algebra; it
  carries no coalgebra, bialgebra or Hopf structure in the diagram API, and the
  diagram only ever uses it through `restrictLeft/restrictRight`, the algebra
  equivalence `overlapSymm : Overlap i j ≃ₐ[R] Overlap j i`, and the triple
  maps;
* morally `O(leftGroup)` should be `D.OverlapCoordinateAlgebra i j` and
  `O(rightGroup)` should be `D.OverlapCoordinateAlgebra j i` — the two
  restrictions of the same overlap chart from the two sides;
* the honest statement of that identification is an `AlgEquiv`, because only
  one side has a Hopf structure. Introducing those two links and *deriving*
  the coordinate-overlap equivalence from the migrated group equality is the
  next prompt's task, and is not done here.

What this round does provide, so the next round has something to compose with,
is the group-side half of the derivation: from
`h : O.leftGroup = O.rightGroup` one gets

* `O.leftIdeal_eq_rightIdeal h : O.leftGroup.ideal = O.rightGroup.ideal`,
* `O.leftGroupAffine_eq_rightGroupAffine h`, equality of the quotient affine
  groups,
* `O.coordBialgEquivOfEq h :
   O.leftGroup.toAffineGroup.Coord ≃ₐc[D.R] O.rightGroup.toAffineGroup.Coord`,
  an actual isomorphism of coordinate Hopf algebras,
* `O.points_eq_of_eq h A`, equality of the subgroups of `A`-points for every
  commutative `D.R`-algebra `A`.
