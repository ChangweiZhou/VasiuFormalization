import RequestProject.Vasiu.TargetMAE3Attachment
import RequestProject.Conditional.AE3RepresentedEqualizerEffectivity

/-!
# Represented equalizer bridge for Target-M AE.3

The represented AE.3 pilot constructs the descended affine group from its
coordinate equalizer, but its base ring is intentionally generic.  This small
adapter pins that ring to the actual `ℤ_(p)` used by Target M.  It does not
construct the missing comparison or reductivity theorem.
-/

namespace VasiuICM

universe v

structure IntegralRepresentedAE3Pilot (p : ℕ) (hp : p.Prime) where
  pilot : AE3RepresentedAmalgamPilot.{0, 0, v}
  /-- A genuine ring identification with the Target-M integral base.  Equality
  of carrier types would not transport the dependent `CommRing` structure. -/
  baseRingEquiv : pilot.R ≃+* IntLocalizedAt p hp

namespace IntegralRepresentedAE3Pilot

variable {p : ℕ} {hp : p.Prime}

noncomputable def descendedGroup
    (X : IntegralRepresentedAE3Pilot.{v} p hp)
    (Q : X.pilot.EqualizerHopfDescent) :
    AffineGroupHopf.{0, v} (IntLocalizedAt p hp) := by
  letI : Algebra X.pilot.R (IntLocalizedAt p hp) :=
    X.baseRingEquiv.toRingHom.toAlgebra
  exact X.pilot.descendedAffineGroup Q |>.baseChange (IntLocalizedAt p hp)

/-! The represented equalizer effectivity package is canonical on the pilot:
its local pullbacks and coordinate comparison are constructed from the same
equalizer, rather than supplied as an unrelated descent object. -/
noncomputable def descendedEffectivity
    (X : IntegralRepresentedAE3Pilot.{v} p hp)
    (Q : X.pilot.EqualizerHopfDescent)
    (hQ : X.pilot.EqualizerEvaluationCompatibility Q) :
    X.pilot.toDiagram.AffineGroupDescentEffectivity X.pilot.localDescentData :=
  X.pilot.toAffineGroupDescentEffectivity Q hQ

theorem descendedEffectivity_group
    (X : IntegralRepresentedAE3Pilot.{v} p hp)
    (Q : X.pilot.EqualizerHopfDescent)
    (hQ : X.pilot.EqualizerEvaluationCompatibility Q) :
    (X.descendedEffectivity Q hQ).DescendedAffineGroup =
      X.pilot.descendedAffineGroup Q :=
  X.pilot.toAffineGroupDescentEffectivity_descendedGroup Q hQ

end IntegralRepresentedAE3Pilot

namespace TargetMAE3Attachment

variable {p : ℕ} {hp : p.Prime}
  {D : ActualShimuraDatum.{v}} {E : GoodEmbeddingBoundary.{v}}
  {B : ModelGeometryBoundary.{v} D.toBoundary}
  {I : ActualTargetMSpineInput p hp D E B}

/-- Construct the Target-M AE.3 attachment from the represented equalizer's
actual descended affine group.  The only remaining inputs are the actual
comparison to the Hodge-carried integral model and reductivity of the
constructed group. -/
noncomputable def ofRepresentedEqualizer
    (X : IntegralRepresentedAE3Pilot.{v} p hp)
    (Q : X.pilot.EqualizerHopfDescent)
    (comparison : AffineGroupHopf.Hom (X.descendedGroup Q)
      I.data.hodgeCover.coverIntegralModel.model)
    (comparison_isIso : comparison.IsIsomorphism) :
    TargetMAE3Attachment I where
  representedIntegralGroup := X.descendedGroup Q
  comparison := comparison
  comparison_isIso := comparison_isIso

/-- The Hodge-carried integral model already carries actual reductivity.  When
the represented comparison is an actual isomorphism, reductivity transports
back to the constructed equalizer group, so no second reductivity supplier is
needed. -/
noncomputable def ofRepresentedEqualizer_of_modelReductive
    (X : IntegralRepresentedAE3Pilot.{v} p hp)
    (Q : X.pilot.EqualizerHopfDescent)
  (comparison : AffineGroupHopf.Hom (X.descendedGroup Q)
      I.data.hodgeCover.coverIntegralModel.model)
    (comparison_isIso : comparison.IsIsomorphism) :
  TargetMAE3Attachment I :=
  ofRepresentedEqualizer X Q comparison comparison_isIso

@[simp] theorem ofRepresentedEqualizer_group
    (X : IntegralRepresentedAE3Pilot.{v} p hp)
    (Q : X.pilot.EqualizerHopfDescent)
    (comparison : AffineGroupHopf.Hom (X.descendedGroup Q)
      I.data.hodgeCover.coverIntegralModel.model)
    (comparison_isIso : comparison.IsIsomorphism) :
    (ofRepresentedEqualizer X Q comparison comparison_isIso).representedIntegralGroup =
      X.descendedGroup Q := rfl

end TargetMAE3Attachment

end VasiuICM
