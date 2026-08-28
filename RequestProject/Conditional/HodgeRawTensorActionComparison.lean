import RequestProject.Conditional.MixedTensorRawActionFamily
import RequestProject.Conditional.RawTensorActionFamily
import RequestProject.Conditional.HodgeKodairaSpencerComparison

/-!
# Hodge comparison from a raw indexed tensor action

This file installs the preferred boundary for Lemma `lem:tangent` of
`Vasiu_integral_models_streamlined.tex`.  The primitive Hodge-locus statement
is that its Kodaira--Spencer range is the zero locus of the raw tensor equation
modulo parabolic variation.  The exact Lie range is then derived.
-/

universe uO uR uS uH uI uE

namespace VasiuICM

/-- **Raw-action Hodge-locus data for Lemma `lem:tangent`.**  The tensor Lie
algebra is not a field: it is defined by `rawTensorAction.tensorLie`.  Neither
the exact Kodaira--Spencer range nor a tangent equivalence is stored. -/
structure HodgeLocusRawTensorActionData
    {k : Type uO} [Field k]
    {AmbientLie : Type uH} [AddCommGroup AmbientLie] [Module k AmbientLie]
    (q : Submodule k AmbientLie)
    (SourceTangent : Type uR) [AddCommGroup SourceTangent] [Module k SourceTangent]
    (ι : Type uI) where
  kodairaSpencer : SourceTangent →ₗ[k] AmbientLie ⧸ q
  kodairaSpencer_injective : Function.Injective kodairaSpencer
  rawTensorAction : RawTensorActionFamilyData.{uO, uH, uI, uE}
    (k := k) (H := AmbientLie) ι
  tangent_cut_out_by_raw_tensor_action :
    LinearMap.range kodairaSpencer =
      LinearMap.ker (rawTensorAction.tensorEquationModuloParabolic q)

namespace HodgeLocusRawTensorActionData

variable {k : Type uO} [Field k]
variable {AmbientLie : Type uH} [AddCommGroup AmbientLie] [Module k AmbientLie]
variable {q : Submodule k AmbientLie}
variable {SourceTangent : Type uR} [AddCommGroup SourceTangent] [Module k SourceTangent]
variable {ι : Type uI}

/-- **Exact Kodaira--Spencer range derived from the raw tensor action in Lemma
`lem:tangent`.** -/
theorem kodairaSpencer_range
    (D : HodgeLocusRawTensorActionData q SourceTangent ι) :
    LinearMap.range D.kodairaSpencer =
      LinearMap.range (lieToAmbientQuotient D.rawTensorAction.tensorLie q) := by
  rw [D.tangent_cut_out_by_raw_tensor_action]
  exact D.rawTensorAction.tensorEquationModuloParabolic_ker q

/-- **Lie-range tangent data derived from raw equations in Lemma `lem:tangent`.**
This is the bridge to the existing tangent and cotangent pipeline. -/
noncomputable def toHodgeLocusTangentRangeData
    (D : HodgeLocusRawTensorActionData q SourceTangent ι) :
    HodgeLocusTangentRangeData D.rawTensorAction.tensorLie q SourceTangent where
  kodairaSpencer := D.kodairaSpencer
  kodairaSpencer_injective := D.kodairaSpencer_injective
  kodairaSpencer_range := D.kodairaSpencer_range

end HodgeLocusRawTensorActionData

/-- **Raw tensor-action comparison for Lemma `lem:tangent`.**  It combines the
raw Hodge-locus zero-locus statement with the transverse slice and equation
(6.4) compatibility, without storing a tensor Lie algebra or range equality. -/
structure HodgeRawTensorActionComparison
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
  SiegelParabolicLie : Submodule (IsLocalRing.ResidueField R) AmbientLie
  rawHodgeLocusData :
    let _ := ambientAddCommGroup
    let _ := ambientModule
    HodgeLocusRawTensorActionData.{uR, uR, uH, uI, uE}
      SiegelParabolicLie (ClosedPointTangent R) ι
  SliceLie : let _ := ambientAddCommGroup; let _ := ambientModule
    Submodule (IsLocalRing.ResidueField R) rawHodgeLocusData.rawTensorAction.tensorLie
  sliceTransverse :
    let _ := ambientAddCommGroup
    let _ := ambientModule
    IsCompl SliceLie
      (LieParabolicSubmodule rawHodgeLocusData.rawTensorAction.tensorLie
        SiegelParabolicLie)
  targetSliceIdentification :
    let _ := ambientAddCommGroup
    let _ := ambientModule
    TransportedClosedPointTangent R S theta Hlocal.local_map Hres
      ≃ₗ[IsLocalRing.ResidueField R] SliceLie
  ambientCompatibility :
    let _ := ambientAddCommGroup
    let _ := ambientModule
    rawHodgeLocusData.kodairaSpencer.comp
      (closedPointTangentMap theta Hlocal.local_map Hres) =
    (lieToAmbientQuotient rawHodgeLocusData.rawTensorAction.tensorLie
      SiegelParabolicLie).comp
      (SliceLie.subtype.comp targetSliceIdentification.toLinearMap)

namespace HodgeRawTensorActionComparison

variable {O : Type uO} {R : Type uR} {S : Type uS}
variable [CommRing O] [CommRing R] [CommRing S]
variable [Algebra O R] [Algebra O S]
variable [IsLocalRing R] [IsLocalRing S]
variable {theta : R →ₐ[O] S}
variable {Hlocal : CompleteLocalRingHypotheses theta}
variable {Hres : ResidueFieldMapSurjective theta Hlocal.local_map}
variable {ι : Type uI}

attribute [local instance] HodgeRawTensorActionComparison.ambientAddCommGroup
attribute [local instance] HodgeRawTensorActionComparison.ambientModule

/-- **Kodaira--Spencer comparison derived from raw tensor equations in Lemma
`lem:tangent`.** -/
noncomputable def toHodgeKodairaSpencerComparison
    (C : HodgeRawTensorActionComparison theta Hlocal Hres ι) :
    HodgeKodairaSpencerComparison theta Hlocal Hres where
  AmbientLie := C.AmbientLie
  ambientAddCommGroup := C.ambientAddCommGroup
  ambientModule := C.ambientModule
  TensorLie := C.rawHodgeLocusData.rawTensorAction.tensorLie
  SiegelParabolicLie := C.SiegelParabolicLie
  SliceLie := C.SliceLie
  sliceTransverse := C.sliceTransverse
  sourceRangeData := C.rawHodgeLocusData.toHodgeLocusTangentRangeData
  targetSliceIdentification := C.targetSliceIdentification
  ambientCompatibility := C.ambientCompatibility

/-- The raw-action Hodge comparison proves tangent bijectivity in equation
(6.4) of the source. -/
theorem tangentMap_bijective
    (C : HodgeRawTensorActionComparison theta Hlocal Hres ι) :
    Function.Bijective (closedPointTangentMap theta Hlocal.local_map Hres) :=
  C.toHodgeKodairaSpencerComparison
    |>.toHodgeLieTangentComparison_tangentMap_bijective

/-- The raw-action Hodge comparison supplies cotangent surjectivity for
Proposition `prop:completed-local`. -/
theorem toCotangentMapSurjective
    (C : HodgeRawTensorActionComparison.{uO, uR, uS, uH, uI, uE}
      theta Hlocal Hres ι) : CotangentMapSurjective theta :=
  C.toHodgeKodairaSpencerComparison
    |>.toHodgeLieTangentComparison_toCotangentMapSurjective

end HodgeRawTensorActionComparison
end VasiuICM

namespace VasiuICM

/-! ## Source-faithful mixed-tensor boundary -/

/-- **One-family mixed-tensor compatibility layer — Lemma `lem:tangent`.**
Unlike `HodgeRawTensorActionComparison`, this does not accept arbitrary raw
maps: its raw family is constructed from supplied tensors using the Leibniz
action of §3.1.  It intentionally does not distinguish the bounded admissible
family from the full locus family; `HodgeTwoTierTensorComparison` is the
preferred source-faithful interface when that distinction matters. -/
structure HodgeMixedTensorActionComparison
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S] [IsLocalRing R] [IsLocalRing S]
    (theta : R →ₐ[O] S) (Hlocal : CompleteLocalRingHypotheses theta)
    (Hres : ResidueFieldMapSurjective theta Hlocal.local_map)
    (ι : Type uI) [Fintype ι] where
  StandardModule : Type uE
  standardAddCommGroup : AddCommGroup StandardModule
  standardModule : Module (IsLocalRing.ResidueField R) StandardModule
  AmbientLie : Type uH
  ambientAddCommGroup : AddCommGroup AmbientLie
  ambientModule : Module (IsLocalRing.ResidueField R) AmbientLie
  ambientRepresentation :
    let _ := standardAddCommGroup; let _ := standardModule
    let _ := ambientAddCommGroup; let _ := ambientModule
    AmbientLinearRepresentation (IsLocalRing.ResidueField R) AmbientLie StandardModule
  tensorFamily :
    let _ := standardAddCommGroup; let _ := standardModule
    MixedTensorFamily (IsLocalRing.ResidueField R) StandardModule ι
  SiegelParabolicLie :
    let _ := ambientAddCommGroup; let _ := ambientModule
    Submodule (IsLocalRing.ResidueField R) AmbientLie
  kodairaSpencer :
    let _ := ambientAddCommGroup; let _ := ambientModule
    ClosedPointTangent R →ₗ[IsLocalRing.ResidueField R]
      AmbientLie ⧸ SiegelParabolicLie
  kodairaSpencer_injective : Function.Injective kodairaSpencer
  tangent_cut_out_by_mixed_tensor_action :
    let _ := standardAddCommGroup; let _ := standardModule
    let _ := ambientAddCommGroup; let _ := ambientModule
    LinearMap.range kodairaSpencer = LinearMap.ker
      ((tensorFamily.toRawTensorActionFamilyData ambientRepresentation)
        |>.tensorEquationModuloParabolic SiegelParabolicLie)
  SliceLie :
    let _ := standardAddCommGroup; let _ := standardModule
    let _ := ambientAddCommGroup; let _ := ambientModule
    Submodule (IsLocalRing.ResidueField R)
      (tensorFamily.infinitesimalStabilizer ambientRepresentation)
  sliceTransverse :
    let _ := standardAddCommGroup; let _ := standardModule
    let _ := ambientAddCommGroup; let _ := ambientModule
    IsCompl SliceLie (LieParabolicSubmodule
      (tensorFamily.infinitesimalStabilizer ambientRepresentation)
      SiegelParabolicLie)
  targetSliceIdentification :
    let _ := standardAddCommGroup; let _ := standardModule
    let _ := ambientAddCommGroup; let _ := ambientModule
    TransportedClosedPointTangent R S theta Hlocal.local_map Hres ≃ₗ[IsLocalRing.ResidueField R] SliceLie
  ambientCompatibility :
    let _ := standardAddCommGroup; let _ := standardModule
    let _ := ambientAddCommGroup; let _ := ambientModule
    kodairaSpencer.comp (closedPointTangentMap theta Hlocal.local_map Hres) =
      (lieToAmbientQuotient
        (tensorFamily.infinitesimalStabilizer ambientRepresentation)
        SiegelParabolicLie).comp
        (SliceLie.subtype.comp targetSliceIdentification.toLinearMap)

namespace HodgeMixedTensorActionComparison

variable {O : Type uO} {R : Type uR} {S : Type uS}
variable [CommRing O] [CommRing R] [CommRing S]
variable [Algebra O R] [Algebra O S] [IsLocalRing R] [IsLocalRing S]
variable {theta : R →ₐ[O] S} {Hlocal : CompleteLocalRingHypotheses theta}
variable {Hres : ResidueFieldMapSurjective theta Hlocal.local_map}
variable {ι : Type uI} [Fintype ι]

attribute [local instance] HodgeMixedTensorActionComparison.standardAddCommGroup
attribute [local instance] HodgeMixedTensorActionComparison.standardModule
attribute [local instance] HodgeMixedTensorActionComparison.ambientAddCommGroup
attribute [local instance] HodgeMixedTensorActionComparison.ambientModule

/-- Forgetting only the source-faithful construction produces the existing raw
comparison, so all quotient and tangent proofs for Lemma `lem:tangent` are
reused unchanged. -/
noncomputable def toHodgeRawTensorActionComparison
    (C : HodgeMixedTensorActionComparison theta Hlocal Hres ι) :
    HodgeRawTensorActionComparison theta Hlocal Hres ι where
  AmbientLie := C.AmbientLie
  ambientAddCommGroup := C.ambientAddCommGroup
  ambientModule := C.ambientModule
  SiegelParabolicLie := C.SiegelParabolicLie
  rawHodgeLocusData :=
    { kodairaSpencer := C.kodairaSpencer
      kodairaSpencer_injective := C.kodairaSpencer_injective
      rawTensorAction := C.tensorFamily.toRawTensorActionFamilyData C.ambientRepresentation
      tangent_cut_out_by_raw_tensor_action := C.tangent_cut_out_by_mixed_tensor_action }
  SliceLie := C.SliceLie
  sliceTransverse := C.sliceTransverse
  targetSliceIdentification := C.targetSliceIdentification
  ambientCompatibility := C.ambientCompatibility

/-- The actual mixed-tensor Hodge comparison supplies cotangent surjectivity
for Proposition `prop:completed-local` through the existing raw-action route. -/
theorem toCotangentMapSurjective
    (C : HodgeMixedTensorActionComparison theta Hlocal Hres ι) :
    CotangentMapSurjective theta :=
  C.toHodgeRawTensorActionComparison.toCotangentMapSurjective

end HodgeMixedTensorActionComparison
end VasiuICM
