import RequestProject.Conditional.HodgeKodairaSpencerComparison

/-!
# Tensor-equation formulation of the Hodge tangent comparison

This file preserves a compatibility input for Lemma `lem:tangent` of
`Vasiu_integral_models_streamlined.tex`: the Hodge-locus tangent is cut out by
descended linearized tensor equations whose prequotient kernel is `𝔤 + 𝔮`.
The preferred source boundary is now `HodgeRawTensorActionComparison`, which
derives that kernel identity from a raw action.
-/

universe uO uR uS uH uAuxH

namespace VasiuICM

/-- **Linearized-tensor-equation Kodaira–Spencer input for Lemma
`lem:tangent`.**

This retains the actual Kodaira–Spencer map, transverse slice, and ambient
compatibility diagram, but replaces a primitive exact range equality by an
actual tensor equation, its prequotient kernel calculation, and the assertion
that those equations cut out the Hodge-locus tangent. -/
structure HodgeTensorEquationComparison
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
  sourceTensorEquationData :
    HodgeLocusTensorEquationData.{uR, uH, uR, uAuxH} TensorLie SiegelParabolicLie (ClosedPointTangent R)
  targetSliceIdentification :
    TransportedClosedPointTangent R S theta Hlocal.local_map Hres
      ≃ₗ[IsLocalRing.ResidueField R] SliceLie
  ambientCompatibility :
    sourceTensorEquationData.kodairaSpencer.comp
      (closedPointTangentMap theta Hlocal.local_map Hres) =
    (lieToAmbientQuotient TensorLie SiegelParabolicLie).comp
      (SliceLie.subtype.comp targetSliceIdentification.toLinearMap)

namespace HodgeTensorEquationComparison

variable {O : Type uO} {R : Type uR} {S : Type uS}
variable [CommRing O] [CommRing R] [CommRing S]
variable [Algebra O R] [Algebra O S]
variable [IsLocalRing R] [IsLocalRing S]
variable {theta : R →ₐ[O] S}
variable {Hlocal : CompleteLocalRingHypotheses theta}
variable {Hres : ResidueFieldMapSurjective theta Hlocal.local_map}

attribute [local instance] HodgeTensorEquationComparison.ambientAddCommGroup
attribute [local instance] HodgeTensorEquationComparison.ambientModule

/-- **Exact-range Kodaira–Spencer comparison derived from the linearized
tensor equations in Lemma `lem:tangent`.**

The source range data are constructed rather than stored; all transverse-slice
and ambient compatibility data are reused unchanged. -/
noncomputable def toHodgeKodairaSpencerComparison
    (C : HodgeTensorEquationComparison theta Hlocal Hres) :
    HodgeKodairaSpencerComparison theta Hlocal Hres where
  AmbientLie := C.AmbientLie
  ambientAddCommGroup := C.ambientAddCommGroup
  ambientModule := C.ambientModule
  TensorLie := C.TensorLie
  SiegelParabolicLie := C.SiegelParabolicLie
  SliceLie := C.SliceLie
  sliceTransverse := C.sliceTransverse
  sourceRangeData := C.sourceTensorEquationData.toHodgeLocusTangentRangeData
  targetSliceIdentification := C.targetSliceIdentification
  ambientCompatibility := C.ambientCompatibility

/-- The tangent map of equation (6.4) is bijective after deriving the exact
Kodaira–Spencer range from the linearized tensor equations. -/
theorem toHodgeKodairaSpencerComparison_tangentMap_bijective
    (C : HodgeTensorEquationComparison theta Hlocal Hres) :
    Function.Bijective (closedPointTangentMap theta Hlocal.local_map Hres) :=
  C.toHodgeKodairaSpencerComparison.toHodgeLieTangentComparison_tangentMap_bijective

/-- The linearized tensor-equation input supplies the cotangent-surjectivity
condition used in Proposition `prop:completed-local`. -/
theorem toHodgeKodairaSpencerComparison_toCotangentMapSurjective
    (C : HodgeTensorEquationComparison theta Hlocal Hres) :
    CotangentMapSurjective theta :=
  C.toHodgeKodairaSpencerComparison
    |>.toHodgeLieTangentComparison_toCotangentMapSurjective

end HodgeTensorEquationComparison
end VasiuICM
