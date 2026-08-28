import RequestProject.Conditional.AE3RepresentedOverlapMigration
import RequestProject.Conditional.AE3ReductiveOverlapRecovery
import RequestProject.Concrete.AffineGroupTransport
import RequestProject.Concrete.GeneralLinearBaseChange

/-!
# Represented recovery on reduced component overlaps

This module connects the normalized-root/SGA 3 big-cell theorem to the actual
component closures constructed by contraction.  After reduction of a pairwise
overlap, the canonical represented common ambient is identified with the
direct general linear group.  Equality proved there is reflected back through
the bialgebra equivalence, yielding the exact `ReducedEqualityData` consumed
by nilpotent-thickening recovery.

The remaining input is deliberately geometric: normalized integral root data,
the represented SGA 3 dense big cell, and identification of its two subgroup
fields with the transported constructed component groups.
-/

namespace VasiuICM

universe u

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry
  ComponentAE3Groups OverlapAE3Groups

namespace AE3RepresentedComponentPiClosure

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (π : O) (hπ : Irreducible π)
variable (R₀ : Type u) [CommRing R₀] [Algebra O R₀]
variable (R : Type u) [CommRing R] [Algebra O R] [Algebra R₀ R]
variable [IsScalarTower O R₀ R] [IsReduced R] [IsNoetherianRing R]
variable [Module.FaithfullyFlat O R]
variable (M₀ : Type u) [AddCommGroup M₀] [Module R₀ M₀]
variable (G : PiLocalizedAE3Group.FreeSourceData O π R₀ M₀)
variable (Chart : Type u)
variable (I : ComponentIdealFamily R Chart)
variable (h : ∀ i, HasHopfClosure O π hπ R₀ R M₀ G Chart I i)

private noncomputable abbrev representedComponents :=
  toComponentClosureData O π hπ R₀ R M₀ G Chart I h

private noncomputable abbrev representedCommonAmbient (i j : Chart) :=
  commonAmbientData O π hπ R₀ R M₀ G Chart I h i j

/-- The reduced common overlap ambient, canonically identified with the
directly represented general linear group over the reduced overlap ring. -/
noncomputable def reducedAmbientEquiv (i j : Chart) :
    (ReducedAmbient O π R₀ R M₀ Chart I G.toSourceData
      (representedComponents O π hπ R₀ R M₀ G Chart I h)
      (representedCommonAmbient O π hπ R₀ R M₀ G Chart I h i j)).Coord
      ≃ₐc[ReducedOverlapRing R Chart I i j]
    (GeneralLinearCoordinate.affineGroup G.Index
      (ReducedOverlapRing R Chart I i j)).Coord := by
  letI : HopfAlgebra (OverlapRing R Chart I i j)
      (GeneralLinearCoordinate.Coordinate G.Index (OverlapRing R Chart I i j)) :=
    GeneralLinearCoordinate.hopfAlgebra G.Index (OverlapRing R Chart I i j)
  letI : HopfAlgebra (ReducedOverlapRing R Chart I i j)
      (GeneralLinearCoordinate.Coordinate G.Index
        (ReducedOverlapRing R Chart I i j)) :=
    GeneralLinearCoordinate.hopfAlgebra G.Index
      (ReducedOverlapRing R Chart I i j)
  change
    ((GeneralLinearCoordinate.affineGroup G.Index
      (OverlapRing R Chart I i j)).baseChange
        (ReducedOverlapRing R Chart I i j)).Coord
      ≃ₐc[ReducedOverlapRing R Chart I i j]
    (GeneralLinearCoordinate.affineGroup G.Index
      (ReducedOverlapRing R Chart I i j)).Coord
  exact GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv G.Index
    (OverlapRing R Chart I i j) (ReducedOverlapRing R Chart I i j)

/-- The actual reduced left component group transported into direct
represented `GL`. -/
noncomputable def transportedReducedLeft (i j : Chart) :
    (GeneralLinearCoordinate.affineGroup G.Index
      (ReducedOverlapRing R Chart I i j)).ClosedSubgroup :=
  AffineGroupHopf.ClosedSubgroup.transport
    (reducedAmbientEquiv O π hπ R₀ R M₀ G Chart I h i j)
    (ReducedLeftGroup O π R₀ R M₀ Chart I G.toSourceData
      (representedComponents O π hπ R₀ R M₀ G Chart I h)
      (representedCommonAmbient O π hπ R₀ R M₀ G Chart I h i j))

/-- The actual reduced right component group transported into direct
represented `GL`. -/
noncomputable def transportedReducedRight (i j : Chart) :
    (GeneralLinearCoordinate.affineGroup G.Index
      (ReducedOverlapRing R Chart I i j)).ClosedSubgroup :=
  AffineGroupHopf.ClosedSubgroup.transport
    (reducedAmbientEquiv O π hπ R₀ R M₀ G Chart I h i j)
    (ReducedRightGroup O π R₀ R M₀ Chart I G.toSourceData
      (representedComponents O π hπ R₀ R M₀ G Chart I h)
      (representedCommonAmbient O π hπ R₀ R M₀ G Chart I h i j))

/-- Exact represented SGA 3 evidence for one reduced overlap.  The subgroup
identifications prevent the big-cell theorem from proving equality of
unrelated auxiliary groups. -/
structure ReducedBigCellEvidence (i j : Chart) where
  primeBound : ℕ
  rootBound : ℕ
  rootData : AE3NormalizedRootRecoveryData primeBound rootBound
    (ReducedOverlapRing R Chart I i j) G.Index
  bigCell : SGA3RepresentedBigCellData rootData
  subgroup₁_eq : bigCell.subgroup₁ =
    transportedReducedLeft O π hπ R₀ R M₀ G Chart I h i j
  subgroup₂_eq : bigCell.subgroup₂ =
    transportedReducedRight O π hπ R₀ R M₀ G Chart I h i j
  commonTorus : bigCell.torusFactor₁ = bigCell.torusFactor₂

/-- The source-level identifications required to turn a represented SGA 3
big cell into reduced overlap evidence.  This names the three comparison facts
as one datum tied to the selected `rootData` and `bigCell`, rather than as
loose equalities at each call site. -/
structure ReducedBigCellIdentifications {i j : Chart} {primeBound rootBound : ℕ}
    (rootData : AE3NormalizedRootRecoveryData primeBound rootBound
      (ReducedOverlapRing R Chart I i j) G.Index)
    (bigCell : SGA3RepresentedBigCellData rootData) where
  subgroup₁_eq : bigCell.subgroup₁ =
    transportedReducedLeft O π hπ R₀ R M₀ G Chart I h i j
  subgroup₂_eq : bigCell.subgroup₂ =
    transportedReducedRight O π hπ R₀ R M₀ G Chart I h i j
  commonTorus : bigCell.torusFactor₁ = bigCell.torusFactor₂

/-- Package the represented SGA 3 datum on the reduced overlap from the named
source-identification datum. -/
def ReducedBigCellEvidence.ofIdentifications {i j : Chart} {primeBound rootBound : ℕ}
    (rootData : AE3NormalizedRootRecoveryData primeBound rootBound
      (ReducedOverlapRing R Chart I i j) G.Index)
    (bigCell : SGA3RepresentedBigCellData rootData)
    (ids : ReducedBigCellIdentifications O π hπ R₀ R M₀ G Chart I h
      rootData bigCell) :
    ReducedBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j :=
  ⟨primeBound, rootBound, rootData, bigCell, ids.subgroup₁_eq,
    ids.subgroup₂_eq, ids.commonTorus⟩

/-- Package the represented SGA 3 datum on the reduced overlap with the two
constructed reduced pullbacks it actually compares. -/
def ReducedBigCellEvidence.ofSGA3 {i j : Chart} {primeBound rootBound : ℕ}
    (rootData : AE3NormalizedRootRecoveryData primeBound rootBound
      (ReducedOverlapRing R Chart I i j) G.Index)
    (bigCell : SGA3RepresentedBigCellData rootData)
    (subgroup₁_eq : bigCell.subgroup₁ =
      transportedReducedLeft O π hπ R₀ R M₀ G Chart I h i j)
    (subgroup₂_eq : bigCell.subgroup₂ =
      transportedReducedRight O π hπ R₀ R M₀ G Chart I h i j)
    (commonTorus : bigCell.torusFactor₁ = bigCell.torusFactor₂) :
    ReducedBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j :=
  ReducedBigCellEvidence.ofIdentifications O π hπ R₀ R M₀ G Chart I h
    rootData bigCell
    ⟨subgroup₁_eq, subgroup₂_eq, commonTorus⟩

/-- The represented big-cell theorem gives equality of the two transported
constructed component groups. -/
theorem transportedReducedGroups_equal {i j : Chart}
    (E : ReducedBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j) :
    transportedReducedLeft O π hπ R₀ R M₀ G Chart I h i j =
      transportedReducedRight O π hπ R₀ R M₀ G Chart I h i j := by
  rw [← E.subgroup₁_eq, ← E.subgroup₂_eq]
  exact E.bigCell.closedSubgroups_eq E.commonTorus

/-- Equality of the actual constructed component groups over the reduced
overlap, reflected through the canonical ambient bialgebra equivalence. -/
theorem reducedGroups_equal {i j : Chart}
    (E : ReducedBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j) :
    ReducedLeftGroup O π R₀ R M₀ Chart I G.toSourceData
        (representedComponents O π hπ R₀ R M₀ G Chart I h)
        (representedCommonAmbient O π hπ R₀ R M₀ G Chart I h i j) =
      ReducedRightGroup O π R₀ R M₀ Chart I G.toSourceData
        (representedComponents O π hπ R₀ R M₀ G Chart I h)
        (representedCommonAmbient O π hπ R₀ R M₀ G Chart I h i j) :=
  (AffineGroupHopf.ClosedSubgroup.transport_injective
    (reducedAmbientEquiv O π hπ R₀ R M₀ G Chart I h i j))
    (transportedReducedGroups_equal O π hπ R₀ R M₀ G Chart I h E)

/-- The exact reduced-equality package consumed by the existing overlap
nilpotent-thickening stage. -/
noncomputable def toReducedEqualityData {i j : Chart}
    (E : ReducedBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j) :
    ReducedEqualityData O π R₀ R M₀ Chart I G.toSourceData
      (representedComponents O π hπ R₀ R M₀ G Chart I h)
      (representedCommonAmbient O π hπ R₀ R M₀ G Chart I h i j) :=
  ⟨reducedGroups_equal O π hπ R₀ R M₀ G Chart I h E⟩

/-! ## Recovery over the nilpotent overlap itself -/

/-- Represented root/big-cell evidence over the full (possibly nonreduced)
overlap.  This is the exact geometric output of the nilpotent torus/root
recovery argument: its subgroup fields are pinned to the two constructed
pullbacks, so the final SGA 3 big-cell application is no longer a free
overlap-equality supplier. -/
structure FullBigCellEvidence (i j : Chart) where
  primeBound : ℕ
  rootBound : ℕ
  rootData : AE3NormalizedRootRecoveryData primeBound rootBound
    (OverlapRing R Chart I i j) G.Index
  bigCell : SGA3RepresentedBigCellData rootData
  subgroup₁_eq : bigCell.subgroup₁ =
    LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData
      (representedComponents O π hπ R₀ R M₀ G Chart I h)
      (representedCommonAmbient O π hπ R₀ R M₀ G Chart I h i j)
  subgroup₂_eq : bigCell.subgroup₂ =
    RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData
      (representedComponents O π hπ R₀ R M₀ G Chart I h)
      (representedCommonAmbient O π hπ R₀ R M₀ G Chart I h i j)
  commonTorus : bigCell.torusFactor₁ = bigCell.torusFactor₂

/-- The source-level identifications required to turn a represented SGA 3
big cell over the nonreduced overlap into full overlap evidence.  The subgroup
fields are explicitly tied to the two constructed pullbacks, and the torus
field records the common torus comparison used by SGA 3. -/
structure FullBigCellIdentifications {i j : Chart} {primeBound rootBound : ℕ}
    (rootData : AE3NormalizedRootRecoveryData primeBound rootBound
      (OverlapRing R Chart I i j) G.Index)
    (bigCell : SGA3RepresentedBigCellData rootData) where
  subgroup₁_eq : bigCell.subgroup₁ =
    LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData
      (representedComponents O π hπ R₀ R M₀ G Chart I h)
      (representedCommonAmbient O π hπ R₀ R M₀ G Chart I h i j)
  subgroup₂_eq : bigCell.subgroup₂ =
    RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData
      (representedComponents O π hπ R₀ R M₀ G Chart I h)
      (representedCommonAmbient O π hπ R₀ R M₀ G Chart I h i j)
  commonTorus : bigCell.torusFactor₁ = bigCell.torusFactor₂

/-- Package full-overlap represented evidence from the named source
identification datum. -/
def FullBigCellEvidence.ofIdentifications {i j : Chart} {primeBound rootBound : ℕ}
    (rootData : AE3NormalizedRootRecoveryData primeBound rootBound
      (OverlapRing R Chart I i j) G.Index)
    (bigCell : SGA3RepresentedBigCellData rootData)
    (ids : FullBigCellIdentifications O π hπ R₀ R M₀ G Chart I h
      rootData bigCell) :
    FullBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j :=
  ⟨primeBound, rootBound, rootData, bigCell, ids.subgroup₁_eq,
    ids.subgroup₂_eq, ids.commonTorus⟩

/-- Package a represented SGA 3 big-cell construction as the exact full-overlap
evidence consumed by quotient-indexed descent.  The two equalities explicitly
identify the SGA 3 subgroups with the constructed pullbacks; therefore this
constructor cannot turn an unrelated big-cell comparison into overlap
evidence. -/
def FullBigCellEvidence.ofSGA3 {i j : Chart} {primeBound rootBound : ℕ}
    (rootData : AE3NormalizedRootRecoveryData primeBound rootBound
      (OverlapRing R Chart I i j) G.Index)
    (bigCell : SGA3RepresentedBigCellData rootData)
    (subgroup₁_eq : bigCell.subgroup₁ =
      LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData
        (representedComponents O π hπ R₀ R M₀ G Chart I h)
        (representedCommonAmbient O π hπ R₀ R M₀ G Chart I h i j))
    (subgroup₂_eq : bigCell.subgroup₂ =
      RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData
        (representedComponents O π hπ R₀ R M₀ G Chart I h)
        (representedCommonAmbient O π hπ R₀ R M₀ G Chart I h i j))
    (commonTorus : bigCell.torusFactor₁ = bigCell.torusFactor₂) :
    FullBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j :=
  FullBigCellEvidence.ofIdentifications O π hπ R₀ R M₀ G Chart I h
    rootData bigCell
    ⟨subgroup₁_eq, subgroup₂_eq, commonTorus⟩

/-- Equality on the actual overlap derived from normalized roots and the
represented SGA 3 big cell over that overlap. -/
theorem fullGroups_equal {i j : Chart}
    (E : FullBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j) :
    LeftOverlapGroup O π R₀ R M₀ Chart I G.toSourceData
        (representedComponents O π hπ R₀ R M₀ G Chart I h)
        (representedCommonAmbient O π hπ R₀ R M₀ G Chart I h i j) =
      RightOverlapGroup O π R₀ R M₀ Chart I G.toSourceData
        (representedComponents O π hπ R₀ R M₀ G Chart I h)
        (representedCommonAmbient O π hπ R₀ R M₀ G Chart I h i j) := by
  rw [← E.subgroup₁_eq, ← E.subgroup₂_eq]
  exact E.bigCell.closedSubgroups_eq E.commonTorus

/-- Full-overlap equality automatically gives equality after reduction; no
second reduced big-cell comparison is logically required on this path. -/
theorem reducedGroups_equal_of_full {i j : Chart}
    (E : FullBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j) :
    ReducedLeftGroup O π R₀ R M₀ Chart I G.toSourceData
        (representedComponents O π hπ R₀ R M₀ G Chart I h)
        (representedCommonAmbient O π hπ R₀ R M₀ G Chart I h i j) =
      ReducedRightGroup O π R₀ R M₀ Chart I G.toSourceData
        (representedComponents O π hπ R₀ R M₀ G Chart I h)
        (representedCommonAmbient O π hπ R₀ R M₀ G Chart I h i j) := by
  exact congrArg
    (fun K :
      (representedCommonAmbient O π hπ R₀ R M₀ G Chart I h i j).Ambient.ClosedSubgroup ↦
        K.baseChange (ReducedOverlapRing R Chart I i j))
    (fullGroups_equal O π hπ R₀ R M₀ G Chart I h E)

/-- Reduced equality constructed by scalar extension of the already proved
full-overlap equality. -/
noncomputable def toReducedEqualityDataOfFull {i j : Chart}
    (E : FullBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j) :
    ReducedEqualityData O π R₀ R M₀ Chart I G.toSourceData
      (representedComponents O π hπ R₀ R M₀ G Chart I h)
      (representedCommonAmbient O π hπ R₀ R M₀ G Chart I h i j) :=
  ⟨reducedGroups_equal_of_full O π hπ R₀ R M₀ G Chart I h E⟩

/-- The old nilpotent-thickening interface is constructed from the stronger
source output over the full overlap.  Its formal arguments are ignored because
`FullBigCellEvidence` has already performed the torus/root lifting and the
represented big-cell comparison at the nonreduced level. -/
noncomputable def toNilpotentThickeningRecoveryTheorem {i j : Chart}
    (E : FullBigCellEvidence O π hπ R₀ R M₀ G Chart I h i j) :
    NilpotentThickeningRecoveryTheorem O π R₀ R M₀ Chart I
      G.toSourceData
      (representedComponents O π hπ R₀ R M₀ G Chart I h)
      (representedCommonAmbient O π hπ R₀ R M₀ G Chart I h i j) where
  recover := fun _ _ ↦
    fullGroups_equal O π hπ R₀ R M₀ G Chart I h E

end AE3RepresentedComponentPiClosure

end VasiuICM
