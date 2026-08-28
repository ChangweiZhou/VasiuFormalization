import RequestProject.Vasiu.TargetMAE3RepresentedBridge
import RequestProject.Vasiu.TargetMAE3QuotientIndexedBridge
import RequestProject.Conditional.DerivedCentreReductivity

/-!
# R2A represented equalizer regression

This fixture checks the canonical effectivity edge of the represented pilot.
The later comparison with the Hodge-carried integral model is intentionally not
constructed here, because the current source data does not identify those two
actual groups.
-/

namespace VasiuICM

universe v

theorem represented_equalizer_effectivity_keeps_actual_group
    {p : ℕ} {hp : p.Prime}
    (X : IntegralRepresentedAE3Pilot.{v} p hp)
    (Q : X.pilot.EqualizerHopfDescent)
    (hQ : X.pilot.EqualizerEvaluationCompatibility Q) :
    (X.descendedEffectivity Q hQ).DescendedAffineGroup =
      X.pilot.descendedAffineGroup Q :=
  X.descendedEffectivity_group Q hQ

/-! The remaining R2A edge is exactly the source-specific comparison from the
represented equalizer group to the Hodge-carried integral model. Once that
actual isomorphism is supplied, the attachment exposes both the Target-M
endpoint and transported reductivity; this regression keeps that handoff
explicit without constructing the comparison from its conclusion. -/
theorem represented_comparison_handoff_keeps_target_endpoint
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}} {E : GoodEmbeddingBoundary.{v}}
    {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (X : IntegralRepresentedAE3Pilot.{v} p hp)
    (Q : X.pilot.EqualizerHopfDescent)
    (comparison : AffineGroupHopf.Hom (X.descendedGroup Q)
      I.data.hodgeCover.coverIntegralModel.model)
    (comparison_isIso : comparison.IsIsomorphism) :
    TargetMConclusion I.toSpineInput ∧
      AffineGroupHopf.IsReductive
        (TargetMAE3Attachment.ofRepresentedEqualizer_of_modelReductive
          X Q comparison comparison_isIso).representedIntegralGroup := by
  let A := TargetMAE3Attachment.ofRepresentedEqualizer_of_modelReductive
    X Q comparison comparison_isIso
  exact ⟨(A.conditionalTargetMSpine_with_ae3).1,
    (A.conditionalTargetMSpine_with_ae3).2⟩

theorem represented_comparison_handoff_preserves_points_and_finite_type
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}} {E : GoodEmbeddingBoundary.{v}}
    {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (A : TargetMAE3Attachment I)
    (R : Type) [CommRing R] [Algebra (IntLocalizedAt p hp) R] :
    Nonempty
        (A.representedIntegralGroup.Points R ≃*
          I.data.hodgeCover.coverIntegralModel.model.Points R) ∧
      Algebra.FiniteType (IntLocalizedAt p hp)
        A.representedIntegralGroup.Coord := by
  exact ⟨⟨A.pointsEquiv R⟩, A.represented_finiteType⟩

/-! ## Quotient-indexed represented AE.3 handoff

The fixtures above exercise the *legacy* one-base pilot bridge.  Until
2026-08-23 the source-correct quotient-indexed reduced AE.3 chain had no import
edge into `RequestProject/Vasiu/` at all, so none of its results reached
`TargetMSpine`.  The fixtures below exercise the edge that closes that gap. -/

/-- The quotient-indexed AE.3 attachment exposes the Target-M endpoint together
with reductivity of the constructed group, once the source-specific comparison
is supplied.  As with the legacy fixture, the comparison is a hypothesis; it is
not manufactured from its conclusion. -/
theorem quotient_indexed_comparison_handoff_keeps_target_endpoint
    {p : ℕ} {hp : p.Prime}
    {Dat : ActualShimuraDatum.{0}} {Emb : GoodEmbeddingBoundary.{0}}
    {B : ModelGeometryBoundary.{0} Dat.toBoundary}
    {I : ActualTargetMSpineInput p hp Dat Emb B}
    (X : IntegralQuotientIndexedAE3Data p hp)
    (comparison : AffineGroupHopf.Hom X.descendedGroup
      I.data.hodgeCover.coverIntegralModel.model)
    (comparison_isIso : comparison.IsIsomorphism) :
    TargetMConclusion I.toSpineInput ∧
      AffineGroupHopf.IsReductive X.descendedGroup :=
  TargetMAE3Attachment.quotientIndexed_handoff_keeps_target_endpoint
    (I := I) X comparison comparison_isIso

/-- The production quotient-indexed handoff needs no integral comparison
isomorphism: the common integral ambient and the compatible rational
identification construct it by uniqueness of flat schematic closure. -/
theorem quotient_indexed_generic_fibre_handoff_keeps_target_endpoint
    {p : ℕ} {hp : p.Prime}
    {Dat : ActualShimuraDatum.{0}} {Emb : GoodEmbeddingBoundary.{0}}
    {B : ModelGeometryBoundary.{0} Dat.toBoundary}
    {I : ActualTargetMSpineInput p hp Dat Emb B}
    (X : IntegralQuotientIndexedAE3Data p hp)
    (hodgeToAmbient : AffineGroupHopf.Hom
      I.data.hodgeCover.coverIntegralModel.model X.integralAmbientGroup)
    (hodgeToAmbient_closed : hodgeToAmbient.IsClosedImmersion)
    (ae3GenericToHodge : AffineGroupHopf.Hom
      (X.descendedGroup.baseChange ℚ) I.data.hodgeCover.coverGroup)
    (ae3GenericToHodge_isIso : ae3GenericToHodge.IsIsomorphism)
    (genericCompatibility :
      AffineGroupHopf.Hom.comp (hodgeToAmbient.baseChange ℚ)
          (AffineGroupHopf.Hom.comp
            I.data.hodgeCover.coverIntegralModel.genericFibreComparison_isIso.inv
            ae3GenericToHodge) =
        X.descendedToIntegralAmbient.baseChange ℚ) :
    TargetMConclusion I.toSpineInput ∧
      AffineGroupHopf.IsReductive X.descendedGroup :=
  TargetMAE3Attachment.quotientIndexed_genericFibre_handoff_keeps_target_endpoint
    (I := I) X hodgeToAmbient hodgeToAmbient_closed ae3GenericToHodge
      ae3GenericToHodge_isIso genericCompatibility

/-- The attached represented group is exactly the AE.3 descended group
transported to `ℤ_(p)`: the attachment does not substitute a different group. -/
theorem quotient_indexed_attachment_group_is_ae3_descended_group
    {p : ℕ} {hp : p.Prime}
    {Dat : ActualShimuraDatum.{0}} {Emb : GoodEmbeddingBoundary.{0}}
    {B : ModelGeometryBoundary.{0} Dat.toBoundary}
    {I : ActualTargetMSpineInput p hp Dat Emb B}
    (X : IntegralQuotientIndexedAE3Data p hp)
    (comparison : AffineGroupHopf.Hom X.descendedGroup
      I.data.hodgeCover.coverIntegralModel.model)
    (comparison_isIso : comparison.IsIsomorphism) :
    (TargetMAE3Attachment.ofQuotientIndexedReduced
        (I := I) X comparison comparison_isIso).representedIntegralGroup =
      X.descendedGroup := rfl

/-- The AE.3 endpoint's own conclusion concerns the same group the bridge
attaches: given the quotient-indexed cover-descent package, the descended
affine group over `R` is smooth and reductive. -/
theorem quotient_indexed_bridge_carries_ae3_endpoint
    {p : ℕ} {hp : p.Prime}
    (X : IntegralQuotientIndexedAE3Data p hp)
    (Cov : CorrectedAE3Global.QuotientIndexedReduced.QuotientIndexedCoverDescentTheorems
      X.O X.π X.hπ X.R₀ X.R X.M₀ X.G X.Chart X.I X.h X.D X.E) :
    X.descendedAffineGroupOverBase.IsSmooth ∧
      Cov.GlobalIsReductiveAffineGroup X.descendedAffineGroupOverBase :=
  X.descendedAffineGroupOverBase_smooth_reductive Cov

/- This is the carrier-real but predicate-degenerate worked model from the
derived-centre branch.  It is recorded for coverage only and is not promoted
to the intended Shimura endpoint. -/
theorem represented_derived_centre_model_endpoint_is_actual_reductivity :
    AffineGroupHopf.IsReductive
      DerivedCentreGeometry.RepresentedModel.data.totalClosure.toAffineGroup :=
  DerivedCentreGeometry.RepresentedModel.endpoint

end VasiuICM
