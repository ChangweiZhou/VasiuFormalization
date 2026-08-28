import RequestProject.Concrete.ReductiveGroupScheme
import RequestProject.Concrete.AffineGroupMorphismProperties

/-!
# Regression gate for the `IsReductive` inversion

`VasiuICM.RepresentedGroupBoundary` (`Concrete/AffineGroupMorphismProperties.lean`)
carried two caller-selected fields.

* `IsFppfSurjective` was retired first and replaced by the actual property
  `VasiuICM.AffineGroupHopf.Hom.IsFppfSurjective`.
* `IsReductive` was then replaced by the actual definition
  `VasiuICM.AffineGroupHopf.IsReductive` (`Concrete/ReductiveGroupScheme.lean`),
  in the split form of SGA 3 Exp. XXII–XXVI, with positive witnesses (split
  tori, hence `𝔾ₘ` and the trivial group) and a negative witness (`𝔾ₐ` is
  provably not reductive).

With no field left, **the structure itself has now been retired**, its consumers
migrated to the actual predicate, and the interpreted model of
`VasiuICM.DerivedCentreGeometry` (`Conditional/DerivedCentreReductivity.lean`)
repaired rather than deleted: its groups are forms of the trivial group over
`ℤ_(2)`, so the reductivity obligations that used to be discharged by `trivial`
are now discharged by the *proved*
`VasiuICM.isReductive_of_algebraMap_surjective`.  See
`P2A_ISREDUCTIVE_REPORT.md` and `P2A_CONSUMER_MIGRATION_REPORT.md`.

The fixtures below record the current state exactly, so that neither the retired
structure nor the actual definition can change shape silently.

## Main declarations

This module declares no constants; it consists of checked-message fixtures.
-/

namespace VasiuICM.IsReductiveInversionGate

/-! ## The actual definition exists, on actual represented groups -/

/--
info: @AffineGroupHopf.IsReductive : {k : Type u_1} → [inst : CommRing k] → AffineGroupHopf k → Prop
-/
#guard_msgs in
#check @VasiuICM.AffineGroupHopf.IsReductive

/-! ## The boundary structure and both of its fields are gone

The three fixtures below fail if the caller-selected vocabulary reappears in any
form. -/

/--
error: Unknown identifier `VasiuICM.RepresentedGroupBoundary`
-/
#guard_msgs in
#check @VasiuICM.RepresentedGroupBoundary

/--
error: Unknown identifier `VasiuICM.RepresentedGroupBoundary.IsReductive`
-/
#guard_msgs in
#check @VasiuICM.RepresentedGroupBoundary.IsReductive

/--
error: Unknown identifier `VasiuICM.RepresentedGroupBoundary.IsFppfSurjective`
-/
#guard_msgs in
#check @VasiuICM.RepresentedGroupBoundary.IsFppfSurjective

/-! ## The two derived notions are now unconditional

`IsCentralIsogeny` and `IsCentralQuotient` no longer take a boundary argument:
they are properties of an actual morphism of actual represented groups. -/

/--
info: @AffineGroupHopf.Hom.IsCentralIsogeny : {k : Type u_1} →
  [inst : CommRing k] → {G H : AffineGroupHopf k} → G.Hom H → Prop
-/
#guard_msgs in
#check @VasiuICM.AffineGroupHopf.Hom.IsCentralIsogeny

/--
info: @AffineGroupHopf.Hom.IsCentralQuotient : {k : Type u_1} →
  [inst : CommRing k] → {G Q : AffineGroupHopf k} → G.ClosedSubgroup → G.Hom Q → Prop
-/
#guard_msgs in
#check @VasiuICM.AffineGroupHopf.Hom.IsCentralQuotient

/-! ## Witnesses -/

/--
info: splitTorus_isReductive : ∀ (k : Type u_1) [inst : CommRing k] (r : ℕ), (splitTorus k r).IsReductive
-/
#guard_msgs in
#check @VasiuICM.splitTorus_isReductive

/--
info: multiplicativeGroup_isReductive : ∀ (k : Type u_1) [inst : CommRing k],
  (AffineGroupHopf.multiplicativeGroup k).IsReductive
-/
#guard_msgs in
#check @VasiuICM.multiplicativeGroup_isReductive

/--
info: not_isReductive_additiveGroup : ∀ (k : Type u_1) [inst : CommRing k] [Nontrivial k],
  ¬(AdditiveGroupCoordinate.affineGroup k).IsReductive
-/
#guard_msgs in
#check @VasiuICM.not_isReductive_additiveGroup

/-! ## What the migration added

A form of the trivial group is reductive, and reductivity is invariant under an
actual isomorphism of represented groups — the latter used to be an assumed
field of the derived-centre `StandardTheorems`. -/

/--
info: @isReductive_of_algebraMap_surjective : ∀ {k : Type u_1} [inst : CommRing k] {G : AffineGroupHopf k},
  Function.Surjective ⇑(algebraMap k G.Coord) → G.IsReductive
-/
#guard_msgs in
#check @VasiuICM.isReductive_of_algebraMap_surjective

/--
info: @AffineGroupHopf.IsReductive.of_isIsomorphism : ∀ {k : Type u_1} [inst : CommRing k] {G H : AffineGroupHopf k}
  {φ : G.Hom H}, φ.IsIsomorphism → G.IsReductive → H.IsReductive
-/
#guard_msgs in
#check @VasiuICM.AffineGroupHopf.IsReductive.of_isIsomorphism

end VasiuICM.IsReductiveInversionGate
