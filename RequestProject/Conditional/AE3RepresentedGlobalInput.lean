import RequestProject.Conditional.AE3RepresentedOverlapRecovery
import RequestProject.Conditional.AE3GlobalAmalgamation

/-!
# Represented input to corrected AE.3 global amalgamation

The corrected global module historically accepted a common overlap ambient,
reduced equality, and nilpotent-thickening recovery as three independent
fields.  For the finite-free represented path they are now constructed from
the canonical `GL` overlap ambient and one exact full-overlap represented
big-cell package.  Reduced equality is obtained by scalar extension.  The
source-ordered reduced-overlap path is also exposed: represented SGA 3 evidence
over the reduced overlap supplies `ReducedEqualityData`, and a separately
typed nilpotent-thickening theorem lifts it to the full overlap.
-/

namespace VasiuICM

universe u

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry
  ComponentAE3Groups OverlapAE3Groups

namespace AE3RepresentedComponentPiClosure

variable (D : FiniteAffineAmalgamDiagram)
variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (π : O) (hπ : Irreducible π)
variable (R₀ : Type u) [CommRing R₀] [Algebra O R₀]
variable [Algebra O D.R] [Algebra R₀ D.R]
variable [IsScalarTower O R₀ D.R] [IsReduced D.R] [IsNoetherianRing D.R]
variable [Module.FaithfullyFlat O D.R]
variable (M₀ : Type u) [AddCommGroup M₀] [Module R₀ M₀]
variable (G : PiLocalizedAE3Group.FreeSourceData O π R₀ M₀)
variable (I : ComponentIdealFamily D.R D.Index)
variable (h : ∀ i, HasHopfClosure O π hπ R₀ D.R M₀ G D.Index I i)

private noncomputable abbrev representedComponents :=
  toComponentClosureData O π hπ R₀ D.R M₀ G D.Index I h

/-- The full two-component input expected by global corrected AE.3, with all
three overlap fields constructed on the represented path. -/
noncomputable def toINDTwoComponentData
    (left right : D.Index)
    (left_ne_right : left ≠ right)
    (exhaustive : ∀ k : D.Index, k = left ∨ k = right)
    (full : FullBigCellEvidence O π hπ R₀ D.R M₀ G
      D.Index I h left right) :
    CorrectedAE3Global.INDTwoComponentData D O π R₀ M₀ I
      G.toSourceData
      (representedComponents D O π hπ R₀ M₀ G I h) where
  left := left
  right := right
  left_ne_right := left_ne_right
  exhaustive := exhaustive
  commonAmbient :=
    commonAmbientData O π hπ R₀ D.R M₀ G D.Index I h left right
  reducedEquality :=
    toReducedEqualityDataOfFull O π hπ R₀ D.R M₀ G D.Index I h full
  thickeningRecovery :=
    toNilpotentThickeningRecoveryTheorem O π hπ R₀ D.R M₀ G
      D.Index I h full

/-- The global two-component input built in the source order: first prove the
represented reduced-overlap equality by SGA 3 big-cell data, then supply the
named nilpotent-thickening recovery theorem over the actual overlap
nilradical. -/
noncomputable def toINDTwoComponentDataOfReduced
    (left right : D.Index)
    (left_ne_right : left ≠ right)
    (exhaustive : ∀ k : D.Index, k = left ∨ k = right)
    (reduced : ReducedBigCellEvidence O π hπ R₀ D.R M₀ G
      D.Index I h left right)
    (thickening :
      NilpotentThickeningRecoveryTheorem O π R₀ D.R M₀ D.Index I
        G.toSourceData
        (representedComponents D O π hπ R₀ M₀ G I h)
        (commonAmbientData O π hπ R₀ D.R M₀ G D.Index I h left right)) :
    CorrectedAE3Global.INDTwoComponentData D O π R₀ M₀ I
      G.toSourceData
      (representedComponents D O π hπ R₀ M₀ G I h) where
  left := left
  right := right
  left_ne_right := left_ne_right
  exhaustive := exhaustive
  commonAmbient :=
    commonAmbientData O π hπ R₀ D.R M₀ G D.Index I h left right
  reducedEquality :=
    toReducedEqualityData O π hπ R₀ D.R M₀ G D.Index I h reduced
  thickeningRecovery := thickening

/-- The represented global two-component input built directly from
source-shaped full-overlap data: normalized root data, a represented SGA 3 big
cell, and the named constructed-pullback/common-torus identifications. -/
noncomputable def toINDTwoComponentDataOfIdentifications
    (left right : D.Index)
    (left_ne_right : left ≠ right)
    (exhaustive : ∀ k : D.Index, k = left ∨ k = right)
    {primeBound rootBound : ℕ}
    (rootData : AE3NormalizedRootRecoveryData primeBound rootBound
      (OverlapRing D.R D.Index I left right) G.Index)
    (bigCell : SGA3RepresentedBigCellData rootData)
    (ids : FullBigCellIdentifications O π hπ R₀ D.R M₀ G
      D.Index I h rootData bigCell) :
    CorrectedAE3Global.INDTwoComponentData D O π R₀ M₀ I
      G.toSourceData
      (representedComponents D O π hπ R₀ M₀ G I h) :=
  toINDTwoComponentData D O π hπ R₀ M₀ G I h left right left_ne_right
    exhaustive
    (FullBigCellEvidence.ofIdentifications O π hπ R₀ D.R M₀ G
      D.Index I h rootData bigCell ids)

/-- The represented global two-component input built from source-shaped
reduced-overlap data and the separate nilpotent-thickening theorem.  This is
the source-order analogue of `toINDTwoComponentDataOfIdentifications`. -/
noncomputable def toINDTwoComponentDataOfReducedIdentifications
    (left right : D.Index)
    (left_ne_right : left ≠ right)
    (exhaustive : ∀ k : D.Index, k = left ∨ k = right)
    {primeBound rootBound : ℕ}
    (rootData : AE3NormalizedRootRecoveryData primeBound rootBound
      (ReducedOverlapRing D.R D.Index I left right) G.Index)
    (bigCell : SGA3RepresentedBigCellData rootData)
    (ids : ReducedBigCellIdentifications O π hπ R₀ D.R M₀ G
      D.Index I h rootData bigCell)
    (thickening :
      NilpotentThickeningRecoveryTheorem O π R₀ D.R M₀ D.Index I
        G.toSourceData
        (representedComponents D O π hπ R₀ M₀ G I h)
        (commonAmbientData O π hπ R₀ D.R M₀ G D.Index I h left right)) :
    CorrectedAE3Global.INDTwoComponentData D O π R₀ M₀ I
      G.toSourceData
      (representedComponents D O π hπ R₀ M₀ G I h) :=
  toINDTwoComponentDataOfReduced D O π hπ R₀ M₀ G I h
    left right left_ne_right exhaustive
    (ReducedBigCellEvidence.ofIdentifications O π hπ R₀ D.R M₀ G
      D.Index I h rootData bigCell ids)
    thickening

/-- On the represented path, the overlap equality used by global
amalgamation is a theorem of the normalized-root and big-cell evidence. -/
theorem representedIND_overlapEquality
    (left right : D.Index)
    (left_ne_right : left ≠ right)
    (exhaustive : ∀ k : D.Index, k = left ∨ k = right)
    (full : FullBigCellEvidence O π hπ R₀ D.R M₀ G
      D.Index I h left right) :
    let P := toINDTwoComponentData D O π hπ R₀ M₀ G I h left right
      left_ne_right exhaustive full
    LeftOverlapGroup O π R₀ D.R M₀ D.Index I G.toSourceData
        (representedComponents D O π hπ R₀ M₀ G I h)
        P.commonAmbient =
      RightOverlapGroup O π R₀ D.R M₀ D.Index I G.toSourceData
        (representedComponents D O π hπ R₀ M₀ G I h)
        P.commonAmbient := by
  dsimp
  exact fullGroups_equal O π hπ R₀ D.R M₀ G D.Index I h full

/-- On the source-ordered represented path, the global overlap equality is
obtained from reduced big-cell evidence and the nilpotent-thickening recovery
theorem. -/
theorem representedIND_overlapEquality_ofReduced
    (left right : D.Index)
    (left_ne_right : left ≠ right)
    (exhaustive : ∀ k : D.Index, k = left ∨ k = right)
    (reduced : ReducedBigCellEvidence O π hπ R₀ D.R M₀ G
      D.Index I h left right)
    (thickening :
      NilpotentThickeningRecoveryTheorem O π R₀ D.R M₀ D.Index I
        G.toSourceData
        (representedComponents D O π hπ R₀ M₀ G I h)
        (commonAmbientData O π hπ R₀ D.R M₀ G D.Index I h left right)) :
    let P := toINDTwoComponentDataOfReduced D O π hπ R₀ M₀ G I h
      left right left_ne_right exhaustive reduced thickening
    LeftOverlapGroup O π R₀ D.R M₀ D.Index I G.toSourceData
        (representedComponents D O π hπ R₀ M₀ G I h)
        P.commonAmbient =
      RightOverlapGroup O π R₀ D.R M₀ D.Index I G.toSourceData
        (representedComponents D O π hπ R₀ M₀ G I h)
        P.commonAmbient := by
  dsimp [toINDTwoComponentDataOfReduced]
  exact fullOverlapEquality O π R₀ D.R M₀ D.Index I G.toSourceData
    (representedComponents D O π hπ R₀ M₀ G I h)
    (commonAmbientData O π hπ R₀ D.R M₀ G D.Index I h left right)
    (toReducedEqualityData O π hπ R₀ D.R M₀ G D.Index I h reduced)
    thickening

/-- On the source-shaped represented path, the global overlap equality is
obtained by first constructing the full-overlap evidence from normalized roots,
the represented SGA 3 big cell, and the named pullback/torus identifications. -/
theorem representedIND_overlapEquality_ofIdentifications
    (left right : D.Index)
    (left_ne_right : left ≠ right)
    (exhaustive : ∀ k : D.Index, k = left ∨ k = right)
    {primeBound rootBound : ℕ}
    (rootData : AE3NormalizedRootRecoveryData primeBound rootBound
      (OverlapRing D.R D.Index I left right) G.Index)
    (bigCell : SGA3RepresentedBigCellData rootData)
    (ids : FullBigCellIdentifications O π hπ R₀ D.R M₀ G
      D.Index I h rootData bigCell) :
    let P := toINDTwoComponentDataOfIdentifications D O π hπ R₀ M₀ G I h
      left right left_ne_right exhaustive rootData bigCell ids
    LeftOverlapGroup O π R₀ D.R M₀ D.Index I G.toSourceData
        (representedComponents D O π hπ R₀ M₀ G I h)
        P.commonAmbient =
      RightOverlapGroup O π R₀ D.R M₀ D.Index I G.toSourceData
        (representedComponents D O π hπ R₀ M₀ G I h)
        P.commonAmbient := by
  dsimp [toINDTwoComponentDataOfIdentifications]
  exact representedIND_overlapEquality D O π hπ R₀ M₀ G I h left right
    left_ne_right exhaustive
    (FullBigCellEvidence.ofIdentifications O π hπ R₀ D.R M₀ G
      D.Index I h rootData bigCell ids)

/-- On the source-shaped reduced-overlap path, the global overlap equality is
obtained by constructing reduced equality from normalized roots and SGA 3
big-cell identifications, then applying the separately named thickening
theorem. -/
theorem representedIND_overlapEquality_ofReducedIdentifications
    (left right : D.Index)
    (left_ne_right : left ≠ right)
    (exhaustive : ∀ k : D.Index, k = left ∨ k = right)
    {primeBound rootBound : ℕ}
    (rootData : AE3NormalizedRootRecoveryData primeBound rootBound
      (ReducedOverlapRing D.R D.Index I left right) G.Index)
    (bigCell : SGA3RepresentedBigCellData rootData)
    (ids : ReducedBigCellIdentifications O π hπ R₀ D.R M₀ G
      D.Index I h rootData bigCell)
    (thickening :
      NilpotentThickeningRecoveryTheorem O π R₀ D.R M₀ D.Index I
        G.toSourceData
        (representedComponents D O π hπ R₀ M₀ G I h)
        (commonAmbientData O π hπ R₀ D.R M₀ G D.Index I h left right)) :
    let P := toINDTwoComponentDataOfReducedIdentifications D O π hπ R₀ M₀ G I h
      left right left_ne_right exhaustive rootData bigCell ids thickening
    LeftOverlapGroup O π R₀ D.R M₀ D.Index I G.toSourceData
        (representedComponents D O π hπ R₀ M₀ G I h)
        P.commonAmbient =
      RightOverlapGroup O π R₀ D.R M₀ D.Index I G.toSourceData
        (representedComponents D O π hπ R₀ M₀ G I h)
        P.commonAmbient := by
  dsimp [toINDTwoComponentDataOfReducedIdentifications]
  exact representedIND_overlapEquality_ofReduced D O π hπ R₀ M₀ G I h
    left right left_ne_right exhaustive
    (ReducedBigCellEvidence.ofIdentifications O π hπ R₀ D.R M₀ G
      D.Index I h rootData bigCell ids)
    thickening

end AE3RepresentedComponentPiClosure

end VasiuICM
