import RequestProject.Vasiu.TargetMSpine

/-!
# Represented AE.3 attachment to the Target-M spine

This is the R2A integration seam.  It does not introduce another abstract
group: it requires a represented integral group over `ℤ_(p)` and an actual
isomorphism to the integral group model already embedded in the Hodge cover of
`ActualTargetMSpineInput`.
-/

namespace VasiuICM

universe v

structure TargetMAE3Attachment
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}} {E : GoodEmbeddingBoundary.{v}}
    {B : ModelGeometryBoundary.{v} D.toBoundary}
    (I : ActualTargetMSpineInput p hp D E B) where
  representedIntegralGroup : AffineGroupHopf.{0, v} (IntLocalizedAt p hp)
  comparison : AffineGroupHopf.Hom representedIntegralGroup
    I.data.hodgeCover.coverIntegralModel.model
  comparison_isIso : comparison.IsIsomorphism

namespace TargetMAE3Attachment

variable
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}} {E : GoodEmbeddingBoundary.{v}}
    {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}

/-- Canonical attachment when the represented AE.3 group is already the exact
integral group carried by the Hodge cover.  This is the identity-comparison
base case used by migration tests; it does not manufacture a comparison for a
different group. -/
noncomputable def ofExactIntegralModel :
    TargetMAE3Attachment I where
  representedIntegralGroup := I.data.hodgeCover.coverIntegralModel.model
  comparison := AffineGroupHopf.Hom.id _
  comparison_isIso := by
    constructor
    · intro x y h
      exact h
    · intro x
      exact ⟨x, rfl⟩

theorem representedFlat (A : TargetMAE3Attachment I) :
    A.representedIntegralGroup.IsFlat := by
  letI : Module.Flat (IntLocalizedAt p hp)
      I.data.hodgeCover.coverIntegralModel.model.Coord :=
    I.data.hodgeCover.coverIntegralModel.modelFlat
  exact Module.Flat.of_linearEquiv
    A.comparison_isIso.coordEquiv.symm.toLinearEquiv

@[simp] theorem ofExactIntegralModel_representedIntegralGroup
    : (ofExactIntegralModel (I := I)).representedIntegralGroup =
      I.data.hodgeCover.coverIntegralModel.model := rfl

noncomputable def pointsEquiv (A : TargetMAE3Attachment I)
    (R : Type) [CommRing R] [Algebra (IntLocalizedAt p hp) R] :
    A.representedIntegralGroup.Points R ≃*
      I.data.hodgeCover.coverIntegralModel.model.Points R :=
  A.comparison_isIso.pointsMulEquiv R

theorem conditionalTargetMSpine_with_ae3 (A : TargetMAE3Attachment I) :
    TargetMConclusion I.toSpineInput ∧
      A.representedIntegralGroup.IsFlat :=
  ⟨conditionalActualTargetMSpine I, A.representedFlat⟩

theorem represented_finiteType (A : TargetMAE3Attachment I) :
    Algebra.FiniteType (IntLocalizedAt p hp) A.representedIntegralGroup.Coord :=
  A.representedIntegralGroup.finiteTypeCoord

end TargetMAE3Attachment

end VasiuICM
