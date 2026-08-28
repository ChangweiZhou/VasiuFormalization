import RequestProject.Conditional.LinearizedTensorFamily
import RequestProject.Conditional.HodgeTensorEquationComparison

/-!
# Indexed Hodge-tensor family tangent comparison

This file moves the formal boundary of Lemma `lem:tangent` in
`Vasiu_integral_models_streamlined.tex` from one already-combined equation to
the source's indexed family of Hodge tensors.  The simultaneous equation and
its common kernel are derived in `LinearizedTensorFamilyData`; all existing
Kodaira–Spencer, slice, tangent, and cotangent conclusions are then reused.
-/

universe uO uR uS uH uI uE

namespace VasiuICM

/-- **Hodge-locus tangent data for the tensor family in Lemma `lem:tangent`.**

The actual Kodaira–Spencer map is injective.  Its range is the zero locus of
the simultaneous linearizations of an indexed tensor family.  The combined
linear map and the exact Lie-image range equality are not stored. -/
structure HodgeLocusTensorFamilyData
    {k : Type uO} [Field k]
    {AmbientLie : Type uH} [AddCommGroup AmbientLie] [Module k AmbientLie]
    (TensorLie SiegelParabolicLie : Submodule k AmbientLie)
    (SourceTangent : Type uR) [AddCommGroup SourceTangent] [Module k SourceTangent]
    (ι : Type uI) where
  kodairaSpencer : SourceTangent →ₗ[k] AmbientLie ⧸ SiegelParabolicLie
  kodairaSpencer_injective : Function.Injective kodairaSpencer
  tensorFamily : LinearizedTensorFamilyData.{uO, uH, uI, uE}
    TensorLie SiegelParabolicLie ι
  tangent_cut_out_by_tensor_family :
    let E := tensorFamily.toLinearizedTensorEquationData
    let _ := E.targetAddCommGroup
    let _ := E.targetModule
    LinearMap.range kodairaSpencer =
      LinearMap.ker E.tensorEquationOnAmbientQuotient

namespace HodgeLocusTensorFamilyData

variable {k : Type uO} [Field k]
variable {AmbientLie : Type uH} [AddCommGroup AmbientLie] [Module k AmbientLie]
variable {TensorLie SiegelParabolicLie : Submodule k AmbientLie}
variable {SourceTangent : Type uR} [AddCommGroup SourceTangent] [Module k SourceTangent]
variable {ι : Type uI}

/-- **Single-equation Hodge-locus interface derived from the indexed tensor
family in Lemma `lem:tangent`.** -/
noncomputable def toHodgeLocusTensorEquationData
    (D : HodgeLocusTensorFamilyData TensorLie SiegelParabolicLie SourceTangent ι) :
    HodgeLocusTensorEquationData TensorLie SiegelParabolicLie SourceTangent where
  kodairaSpencer := D.kodairaSpencer
  kodairaSpencer_injective := D.kodairaSpencer_injective
  tensorEquations := D.tensorFamily.toLinearizedTensorEquationData
  tangent_cut_out_by_tensor_equations := D.tangent_cut_out_by_tensor_family

/-- **Exact Kodaira–Spencer range for the indexed Hodge tensor family in Lemma
`lem:tangent`.**  It is a theorem, obtained through the simultaneous equation
and quotient-kernel calculation. -/
theorem kodairaSpencer_range
    (D : HodgeLocusTensorFamilyData
      TensorLie SiegelParabolicLie SourceTangent ι) :
    LinearMap.range D.kodairaSpencer =
      LinearMap.range (lieToAmbientQuotient TensorLie SiegelParabolicLie) := by
  exact D.toHodgeLocusTensorEquationData.kodairaSpencer_range

end HodgeLocusTensorFamilyData

/-- **Indexed tensor-family comparison for Lemma `lem:tangent`.**

This is the legacy indexed compatibility input retaining the actual
Kodaira–Spencer map, transverse slice, and ambient compatibility diagram.  Its
source tangent is cut out by an indexed family of tensor equations; neither a
combined equation nor an exact range equality is accepted as primitive. -/
structure HodgeTensorFamilyComparison
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    [IsLocalRing R] [IsLocalRing S]
    (theta : R →ₐ[O] S)
    (Hlocal : CompleteLocalRingHypotheses theta)
    (Hres : ResidueFieldMapSurjective theta Hlocal.local_map)
    (ι : Type uI) where
  AmbientLie : Type uH
  ambientAddCommGroup : AddCommGroup AmbientLie
  ambientModule : Module (IsLocalRing.ResidueField R) AmbientLie
  TensorLie : Submodule (IsLocalRing.ResidueField R) AmbientLie
  SiegelParabolicLie : Submodule (IsLocalRing.ResidueField R) AmbientLie
  SliceLie : Submodule (IsLocalRing.ResidueField R) TensorLie
  sliceTransverse :
    IsCompl SliceLie (LieParabolicSubmodule TensorLie SiegelParabolicLie)
  sourceTensorFamilyData :
    let _ := ambientAddCommGroup
    let _ := ambientModule
    HodgeLocusTensorFamilyData.{uR, uR, uH, uI, uE}
      TensorLie SiegelParabolicLie (ClosedPointTangent R) ι
  targetSliceIdentification :
    TransportedClosedPointTangent R S theta Hlocal.local_map Hres
      ≃ₗ[IsLocalRing.ResidueField R] SliceLie
  ambientCompatibility :
    let _ := ambientAddCommGroup
    let _ := ambientModule
    sourceTensorFamilyData.kodairaSpencer.comp
      (closedPointTangentMap theta Hlocal.local_map Hres) =
    (lieToAmbientQuotient TensorLie SiegelParabolicLie).comp
      (SliceLie.subtype.comp targetSliceIdentification.toLinearMap)

namespace HodgeTensorFamilyComparison

variable {O : Type uO} {R : Type uR} {S : Type uS}
variable [CommRing O] [CommRing R] [CommRing S]
variable [Algebra O R] [Algebra O S]
variable [IsLocalRing R] [IsLocalRing S]
variable {theta : R →ₐ[O] S}
variable {Hlocal : CompleteLocalRingHypotheses theta}
variable {Hres : ResidueFieldMapSurjective theta Hlocal.local_map}
variable {ι : Type uI}

attribute [local instance] HodgeTensorFamilyComparison.ambientAddCommGroup
attribute [local instance] HodgeTensorFamilyComparison.ambientModule

/-- **Single tensor-equation comparison derived from the indexed family in
Lemma `lem:tangent`.**  All slice and compatibility data are preserved. -/
noncomputable def toHodgeTensorEquationComparison
    (C : HodgeTensorFamilyComparison theta Hlocal Hres ι) :
    HodgeTensorEquationComparison theta Hlocal Hres where
  AmbientLie := C.AmbientLie
  ambientAddCommGroup := C.ambientAddCommGroup
  ambientModule := C.ambientModule
  TensorLie := C.TensorLie
  SiegelParabolicLie := C.SiegelParabolicLie
  SliceLie := C.SliceLie
  sliceTransverse := C.sliceTransverse
  sourceTensorEquationData := C.sourceTensorFamilyData.toHodgeLocusTensorEquationData
  targetSliceIdentification := C.targetSliceIdentification
  ambientCompatibility := C.ambientCompatibility

/-- The indexed Hodge tensor family proves that the tangent map of equation
(6.4) is bijective. -/
theorem tangentMap_bijective
    (C : HodgeTensorFamilyComparison theta Hlocal Hres ι) :
    Function.Bijective (closedPointTangentMap theta Hlocal.local_map Hres) :=
  C.toHodgeTensorEquationComparison
    |>.toHodgeKodairaSpencerComparison_tangentMap_bijective

/-- The indexed Hodge tensor family supplies the cotangent-surjectivity input
used by Proposition `prop:completed-local`. -/
theorem toCotangentMapSurjective
    (C : HodgeTensorFamilyComparison.{uO, uR, uS, uH, uI, uE}
      theta Hlocal Hres ι) :
    CotangentMapSurjective theta :=
  C.toHodgeTensorEquationComparison
    |>.toHodgeKodairaSpencerComparison_toCotangentMapSurjective

end HodgeTensorFamilyComparison
end VasiuICM
