# Corrected AE.3: migration of the pairwise-overlap full groups

Scope of this round: **only** the two full overlap groups of
`VasiuICM.AE3ActualPairwiseOverlap`.  Reduced special fibres, tori, torus Lie
algebras, root subgroups and `AUT^{ss}` were deliberately left as they were, and
no Moonen/Vasiu endpoint statement was strengthened.  `RequestProject/MinimalCore.lean`
and `ARISTOTLE_SUMMARY.md` were not touched.

## 1. Base audit

See `AE3_PAIRWISE_OVERLAP_GROUP_BASE_AUDIT.md`.  Result: the overlap base is
`D.R` — the strict henselization carried by the source package — and the
package distinguishes no other overlap base (`quotientIdeal : Index → Ideal R`
is declared but consumed nowhere, and every local/overlap/triple algebra and
restriction map in the package and in `FiniteAffineAmalgamDiagram` is over the
single ring `R`).

## 2. What changed

### `VasiuICM.AE3ActualPairwiseOverlap` (`RequestProject/Conditional/VasiuAE3ActualSourceData.lean`)

Before:

```lean
AmbientRepresentedGroup : Type u
leftGroup  : Set AmbientRepresentedGroup
rightGroup : Set AmbientRepresentedGroup
reduction  : AmbientRepresentedGroup → ReducedAmbientGroup
left_reduction  : Set.MapsTo reduction leftGroup leftReducedGroup
right_reduction : Set.MapsTo reduction rightGroup rightReducedGroup
```

After:

```lean
ambientGroup : AffineGroupHopf.{u, u} D.R
leftGroup  : ambientGroup.ClosedSubgroup
rightGroup : ambientGroup.ClosedSubgroup
reduction  : ambientGroup.ClosedSubgroup → ReducedAmbientGroup
left_reduction  : reduction leftGroup  ∈ leftReducedGroup
right_reduction : reduction rightGroup ∈ rightReducedGroup
```

No parallel `Set AmbientRepresentedGroup` representation was retained; the bare
ambient type is gone.  The `reduction` fields changed only because the change of
the two full groups mechanically forced it (a `Set.MapsTo` statement is not
typeable when the source is a single closed-subgroup object); their target is
still the blueprint carrier `ReducedAmbientGroup`, whose repair is a separate
task.

`ClosedSubgroup` was chosen over "affine group + closed immersion" because in
the pinned API a closed immersion of affine groups *is* a surjection of
coordinate Hopf algebras, i.e. exactly the Hopf-ideal datum, while the
`ClosedSubgroup` form keeps every downstream equality an equality of objects of
one fixed type.

### Derived consequences of the overlap equality (new)

All in namespace `VasiuICM.AE3ActualPairwiseOverlap`, each taking
`h : O.leftGroup = O.rightGroup`:

| declaration | conclusion |
| --- | --- |
| `leftIdeal_eq_rightIdeal` | `O.leftGroup.ideal = O.rightGroup.ideal` (equality of actual Hopf ideals) |
| `eq_of_ideal_eq` | converse: equal Hopf ideals give equal closed subgroups |
| `leftGroupAffine_eq_rightGroupAffine` | `O.leftGroup.toAffineGroup = O.rightGroup.toAffineGroup` |
| `coordBialgEquivOfEq` | `O.leftGroup.toAffineGroup.Coord ≃ₐc[D.R] O.rightGroup.toAffineGroup.Coord` |
| `points_eq_of_eq` | `O.leftGroup.points A = O.rightGroup.points A` for every commutative `D.R`-algebra `A` |

The `BialgEquiv` is built from `VasiuICM.HopfIdeal.quotientCongrBialg`, so the
identification of the two quotient coordinate algebras preserves
comultiplication, counit and antipode; it is an isomorphism of affine groups,
not merely of the underlying affine schemes.

### General closed-subgroup API (new, `RequestProject/Concrete/AffineClosedSubgroup.lean`)

* `AffineGroupHopf.ClosedSubgroup.ext` (`@[ext]`), `ideal_injective`,
  `eq_iff_ideal_eq` — equality of closed subgroups **is** equality of the
  defining Hopf ideals.
* `AffineGroupHopf.ClosedSubgroup.whole` — the whole group as a closed subgroup
  of itself (cut out by `⊥`), with `whole_ideal`.
* `AffineGroupHopf.T_ne_one` and `AffineGroupHopf.mu_ne_whole` — over a
  nontrivial base, `μₙ` is a **proper** closed subgroup of `𝔾ₘ`.

### Case outputs

`AE3CasePLieRecoverableEvidence.overlapEquality`,
`AE3CaseEqualCharacteristicZeroEvidence.overlapEquality`,
`AE3FullOverlapEqualityTheorem.apply_theorem`, the semisimple `AUT^{ss}` branch
and `AE3ActualTypedCaseEvidence.fullOverlapEquality` are syntactically
unchanged — they still read `O.leftGroup = O.rightGroup` — but that equality is
now an equality of actual Hopf closed subgroups of an actual affine group over
`D.R`.  The big-cell and rigidity interfaces remain external theorem
interfaces, as permitted; only their **conclusion** was retyped.  No proposition
of the form "set equality represents group equality" was added, and a gate fails
the build if one is introduced.

### Downstream

`RequestProject/MoonenClaim592ActualSourceCore.lean`: the diagram-level overlap
objects now use `Ambient := fun o => (O o.1 o.2).ambientGroup.ClosedSubgroup`
(`AE3OverlapObjects.Ambient` is an arbitrary carrier family, so the two public
endpoints and their statements are unchanged).

## 3. Anti-vacuity

`RequestProject/Audit/TrivialAE3Model.lean`: the audit model's pairwise overlap
now has

```text
ambientGroup = 𝔾ₘ over Base = AlgebraicClosure ℚ
leftGroup    = μ₂
rightGroup   = μ₂
```

with the checked theorems

* `trivialOverlap_groups_eq` — the case evidence's overlap equality, now an
  equality of actual Hopf closed subgroups;
* `trivialOverlap_leftGroup_eq_muTwo`;
* `trivialOverlap_ideals_eq` — the derived equality of defining Hopf ideals;
* `trivialOverlap_leftGroup_ne_whole` — the negative witness: `μ₂` is **not**
  the whole ambient group `𝔾ₘ`, so the overlap equality is an equality of a
  proper closed subgroup with itself, not a degenerate identity.

Everything above the two full groups in that model is still degenerate, which is
what Gate G1 is meant to exhibit.

## 4. Regression gate

`RequestProject/Audit/GateTests.lean` gained a "pairwise-overlap group guard"
which fails the build if

* `AmbientRepresentedGroup` reappears as a field of
  `VasiuICM.AE3ActualPairwiseOverlap`, or `ambientGroup` disappears or stops
  being valued in `VasiuICM.AffineGroupHopf`;
* `leftGroup` or `rightGroup` stops mentioning the actual closed-subgroup
  carrier `VasiuICM.AffineGroupHopf.ClosedSubgroup`, or becomes a `Set` again;
* any of `leftIdeal_eq_rightIdeal`, `eq_of_ideal_eq`,
  `leftGroupAffine_eq_rightGroupAffine`, `coordBialgEquivOfEq`,
  `points_eq_of_eq`, `ClosedSubgroup.ext`, `ClosedSubgroup.whole`,
  `mu_ne_whole` disappears;
* a declaration named `SetEqualityRepresentsGroupEquality` is introduced.

The guard was checked to be discriminating: temporarily renaming
`points_eq_of_eq` and temporarily re-adding an `AmbientRepresentedGroup` field
each made the build fail with the corresponding gate error, and the file was
restored afterwards.

## 5. Verification

```text
lake build RequestProject.Conditional.VasiuAE3ActualSourceData   ok
bash scripts/run_semantic_gates.sh                               gates: PASS
    semantic gate regression suite: 30 expectations met
    semantic gates: 0 violations, 113 findings
rg -n 'PANIC|loose bvar|lean_panic_fn' AUDIT/build.log           no match
lake build                                                       Build completed successfully (8317 jobs)
```

No `sorry`, `admit`, new `axiom`, `unsafe` or `implemented_by` was introduced.

## 6. Status after this round

The three corrected-AE.3 cases now conclude an equality of **actual affine
closed subgroups** of an actual ambient affine group over the overlap base, and
that equality yields equality of the defining Hopf ideals, of the quotient
affine groups, and of the groups of `A`-points for every `A`.

Still open and unchanged by this round: the reduced-special-fibre carrier, the
torus / torus-Lie / root-subgroup layers, `AUT^{ss}`, and the derivation of the
coordinate-overlap algebra equivalence from the migrated group equality.

---

## 7. Correction, 2026-08-10 — the base of this migration is wrong

The previous statement "the overlap base is `D.R`" (see
`AE3_PAIRWISE_OVERLAP_GROUP_BASE_AUDIT.md` §1, now marked superseded) described
the old formal package, not Vasiu's source.  Source fidelity requires quotient
component bases `R/I_i` and pairwise overlap bases `R/(I_i+I_j)`.

Vasiu §4.3.6(3) has ideals `I_i ⊂ R`, each an intersection of codimension-zero
primes, with `⋂ I_i = 0`; the local reductive closures `H'_i` live over `R/I_i`;
for two components he sets `R_12 := R/(I_1+I_2)` and compares
`H'_1 ×_{R/I_1} R_12` with `H'_2 ×_{R/I_2} R_12`.

Therefore:

* `ambientGroup : AffineGroupHopf.{u,u} D.R` is over the wrong base and is
  additionally caller-selected, where the source object is the base change of
  the global ambient `GL(M)` to `R/(I_i+I_j)`;
* `leftGroup`, `rightGroup` should be *constructed base changes* of the
  component groups `H'_i / (R/I_i)`, not arbitrary closed subgroups;
* `D.nilradical : Ideal D.R` is the wrong nilradical for the thickening step,
  which the source performs with `N := nilradical(R_12)`.

**Not retracted.**  Everything this report records about *shape* stands: the
move from `Set` of a bare type to `AffineGroupHopf.ClosedSubgroup`, the
resulting ideal/affine-group/`BialgEquiv`/points API
(`leftIdeal_eq_rightIdeal`, `eq_of_ideal_eq`,
`leftGroupAffine_eq_rightGroupAffine`, `coordBialgEquivOfEq`,
`points_eq_of_eq`), the anti-vacuity model and the regression guard are all
retained and must not be reverted.  The corrective rounds keep the shape and
repair the base.

Full analysis: `AE3_COMPONENT_OVERLAP_BASE_SOURCE_CORRECTION.md`.
