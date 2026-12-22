import RequestProject.Conditional.HodgeLieTangentComparison
import RequestProject.Conditional.HodgeLocusTangentRange

/-!
# Kodaira–Spencer formulation of the Hodge tangent comparison

This file replaces the primitive source tangent equivalence for Lemma
`lem:tangent` of `Vasiu_integral_models_streamlined.tex` by the actual
Kodaira–Spencer map, its injectivity, its exact Lie-theoretic range, and the
ambient compatibility diagram.
-/

universe uO uR uS uH

namespace VasiuICM

/-- **Source-faithful Kodaira–Spencer input for Lemma `lem:tangent`.**

This is now a derived compatibility interface; the preferred source-faithful
input is `HodgeTensorEquationComparison`.  The source tangent is the actual
closed-point tangent of the local Hodge locus.  Its Kodaira–Spencer map is
injective with range equal to the image of `TensorLie`; the target tangent is
identified with a transverse formal slice; and `ambientCompatibility` is the
source's compatibility of equation (6.4) with the two ambient deformation
maps.  No tangent equivalence, tangent or cotangent bijectivity, or
completed-local equivalence is stored. -/
structure HodgeKodairaSpencerComparison
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    [IsLocalRing R] [IsLocalRing S]
    (theta : R →ₐ[O] S)
    (Hlocal : CompleteLocalRingHypotheses theta)
    (Hres : ResidueFieldMapSurjective theta Hlocal.local_map) where
  AmbientLie : Type uH
  ambientAddCommGroup : AddCommGroup AmbientLie
  ambientModule : Module (IsLocalRing.ResidueField R) AmbientLie
  TensorLie : Submodule (IsLocalRing.ResidueField R) AmbientLie
  SiegelParabolicLie : Submodule (IsLocalRing.ResidueField R) AmbientLie
  SliceLie : Submodule (IsLocalRing.ResidueField R) TensorLie
  sliceTransverse :
    IsCompl SliceLie (LieParabolicSubmodule TensorLie SiegelParabolicLie)
  sourceRangeData :
    HodgeLocusTangentRangeData TensorLie SiegelParabolicLie (ClosedPointTangent R)
  targetSliceIdentification :
    TransportedClosedPointTangent R S theta Hlocal.local_map Hres
      ≃ₗ[IsLocalRing.ResidueField R] SliceLie
  ambientCompatibility :
    sourceRangeData.kodairaSpencer.comp
      (closedPointTangentMap theta Hlocal.local_map Hres) =
    (lieToAmbientQuotient TensorLie SiegelParabolicLie).comp
      (SliceLie.subtype.comp targetSliceIdentification.toLinearMap)

namespace HodgeKodairaSpencerComparison

variable {O : Type uO} {R : Type uR} {S : Type uS}
variable [CommRing O] [CommRing R] [CommRing S]
variable [Algebra O R] [Algebra O S]
variable [IsLocalRing R] [IsLocalRing S]
variable {theta : R →ₐ[O] S}
variable {Hlocal : CompleteLocalRingHypotheses theta}
variable {Hres : ResidueFieldMapSurjective theta Hlocal.local_map}

attribute [local instance] HodgeKodairaSpencerComparison.ambientAddCommGroup
attribute [local instance] HodgeKodairaSpencerComparison.ambientModule

/-- **Existing Lie-quotient tangent comparison derived from the actual
Kodaira–Spencer range statement in Lemma `lem:tangent`.**

The source identification is derived from injectivity and exact range.  The
required quotient compatibility follows from the ambient compatibility diagram
by applying the canonical equivalence between the Lie quotient and its range. -/
noncomputable def toHodgeLieTangentComparison
    (C : HodgeKodairaSpencerComparison theta Hlocal Hres) :
    HodgeLieTangentComparison theta Hlocal Hres where
  AmbientLie := C.AmbientLie
  ambientAddCommGroup := C.ambientAddCommGroup
  ambientModule := C.ambientModule
  TensorLie := C.TensorLie
  SiegelParabolicLie := C.SiegelParabolicLie
  SliceLie := C.SliceLie
  sliceTransverse := C.sliceTransverse
  sourceTangentIdentification := C.sourceRangeData.sourceTangentEquivLieQuotient
  targetSliceIdentification := C.targetSliceIdentification
  compatibility := by
    ext v
    apply (lieQuotientEquivRange C.TensorLie C.SiegelParabolicLie).injective
    apply Subtype.ext
    simp only [LinearMap.comp_apply]
    calc
      _ = C.sourceRangeData.kodairaSpencer
          (closedPointTangentMap theta Hlocal.local_map Hres v) :=
        C.sourceRangeData.sourceTangentEquivLieQuotient_apply _
      _ = lieToAmbientQuotient C.TensorLie C.SiegelParabolicLie
          (C.SliceLie.subtype (C.targetSliceIdentification v)) := by
        simpa only [LinearMap.comp_apply] using!
          LinearMap.congr_fun C.ambientCompatibility v
      _ = _ := by
        symm
        have hs := sliceComplementEquivLieQuotient_apply C.TensorLie
          C.SiegelParabolicLie C.SliceLie C.sliceTransverse
          (C.targetSliceIdentification v)
        have hr := congrArg (lieQuotientEquivRange C.TensorLie C.SiegelParabolicLie) hs
        exact (congrArg Subtype.val hr).trans
          (congrArg Subtype.val (lieQuotientEquivRange_apply C.TensorLie
            C.SiegelParabolicLie
            (C.SliceLie.subtype (C.targetSliceIdentification v))))

/-- The actual tangent map of equation (6.4) is bijective as a consequence of
the Kodaira–Spencer range statement and slice compatibility in Lemma
`lem:tangent`. -/
theorem toHodgeLieTangentComparison_tangentMap_bijective
    (C : HodgeKodairaSpencerComparison theta Hlocal Hres) :
    Function.Bijective (closedPointTangentMap theta Hlocal.local_map Hres) :=
  C.toHodgeLieTangentComparison.tangentMap_bijective

/-- The Kodaira–Spencer range statement supplies the cotangent-surjectivity
input used in Proposition `prop:completed-local`. -/
theorem toHodgeLieTangentComparison_toCotangentMapSurjective
    (C : HodgeKodairaSpencerComparison theta Hlocal Hres) :
    CotangentMapSurjective theta :=
  C.toHodgeLieTangentComparison.toHodgeCotangentComparison_toCotangentMapSurjective

end HodgeKodairaSpencerComparison
end VasiuICM
