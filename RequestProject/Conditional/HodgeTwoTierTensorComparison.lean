import RequestProject.Conditional.TwoTierMixedTensorFamily
import RequestProject.Conditional.HodgeRawTensorActionComparison
import RequestProject.Conditional.HodgeRawTensorActionCompletedLocal

/-!
# Strong special-case two-tier Hodge tensor comparison

This is the compatibility interface for the strong special case of Lemma
`lem:tangent` and Proposition `prop:completed-local` of `Vasiu_integral_models_streamlined.tex`: the full
locus family drives tangent equations, while the bounded admissible subfamily
alone supplies Lie recovery and reductivity data.
-/

universe uO uR uS uH uI uJ uE
namespace VasiuICM

/-- **Strong special-case two-tier Hodge comparison — Lemma `lem:tangent`.**
Its tensor data assumes that the admissible tier already recovers the target
Lie algebra exactly; the general source-faithful interface is
`HodgeSeparatedTensorComparison`.  Its tangent equation
uses the complete disjoint-union locus family.  Its slice lies in the target
Lie algebra recovered from the admissible tier; no second locus-recovery
identity is stored. -/
structure HodgeTwoTierTensorComparison
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S] [IsLocalRing R] [IsLocalRing S]
    (theta : R →ₐ[O] S) (Hlocal : CompleteLocalRingHypotheses theta)
    (Hres : ResidueFieldMapSurjective theta Hlocal.local_map) where
  StandardModule : Type uE
  standardAddCommGroup : AddCommGroup StandardModule
  standardModule : Module (IsLocalRing.ResidueField R) StandardModule
  AmbientLie : Type uH
  ambientLieRing : LieRing AmbientLie
  ambientLieAlgebra : let _ := ambientLieRing; LieAlgebra (IsLocalRing.ResidueField R) AmbientLie
  ambientRepresentation :
    let _ := standardAddCommGroup; let _ := standardModule
    let _ := ambientLieRing; let _ := ambientLieAlgebra
    AmbientLieRepresentation (IsLocalRing.ResidueField R) AmbientLie StandardModule
  tensorData :
    let _ := standardAddCommGroup; let _ := standardModule
    let _ := ambientLieRing; let _ := ambientLieAlgebra
    TwoTierHodgeTensorData.{uR, uH, uE, uI, uJ} ambientRepresentation
  SiegelParabolicLie :
    let _ := ambientLieRing; let _ := ambientLieAlgebra
    Submodule (IsLocalRing.ResidueField R) AmbientLie
  kodairaSpencer :
    let _ := ambientLieRing; let _ := ambientLieAlgebra
    ClosedPointTangent R →ₗ[IsLocalRing.ResidueField R]
      AmbientLie ⧸ SiegelParabolicLie
  kodairaSpencer_injective : Function.Injective kodairaSpencer
  tangent_cut_out_by_locus_tensor_action :
    let _ := standardAddCommGroup; let _ := standardModule
    let _ := ambientLieRing; let _ := ambientLieAlgebra
    let _ := tensorData.admissibleFintype; let _ := tensorData.extraFintype
    LinearMap.range kodairaSpencer = LinearMap.ker
      ((tensorData.locusFamily.toRawTensorActionFamilyData
        ambientRepresentation.toAmbientLinearRepresentation)
        |>.tensorEquationModuloParabolic SiegelParabolicLie)
  SliceLie :
    let _ := standardAddCommGroup; let _ := standardModule
    let _ := ambientLieRing; let _ := ambientLieAlgebra
    Submodule (IsLocalRing.ResidueField R) tensorData.targetLie.toSubmodule
  sliceTransverse :
    let _ := standardAddCommGroup; let _ := standardModule
    let _ := ambientLieRing; let _ := ambientLieAlgebra
    IsCompl SliceLie (LieParabolicSubmodule
      tensorData.targetLie.toSubmodule SiegelParabolicLie)
  targetSliceIdentification :
    let _ := standardAddCommGroup; let _ := standardModule
    let _ := ambientLieRing; let _ := ambientLieAlgebra
    TransportedClosedPointTangent R S theta Hlocal.local_map Hres
      ≃ₗ[IsLocalRing.ResidueField R] SliceLie
  ambientCompatibility :
    let _ := standardAddCommGroup; let _ := standardModule
    let _ := ambientLieRing; let _ := ambientLieAlgebra
    kodairaSpencer.comp (closedPointTangentMap theta Hlocal.local_map Hres) =
      (lieToAmbientQuotient
        tensorData.targetLie.toSubmodule SiegelParabolicLie).comp
        (SliceLie.subtype.comp targetSliceIdentification.toLinearMap)

namespace HodgeTwoTierTensorComparison

variable {O : Type uO} {R : Type uR} {S : Type uS}
variable [CommRing O] [CommRing R] [CommRing S]
variable [Algebra O R] [Algebra O S] [IsLocalRing R] [IsLocalRing S]
variable {theta : R →ₐ[O] S} {Hlocal : CompleteLocalRingHypotheses theta}
variable {Hres : ResidueFieldMapSurjective theta Hlocal.local_map}

attribute [local instance] HodgeTwoTierTensorComparison.standardAddCommGroup
attribute [local instance] HodgeTwoTierTensorComparison.standardModule
attribute [local instance] HodgeTwoTierTensorComparison.ambientLieRing
attribute [local instance] HodgeTwoTierTensorComparison.ambientLieAlgebra

/-- Forgetting the tier distinction gives the established one-family
compatibility layer, with the full locus family as its tensor input. -/
noncomputable def toHodgeMixedTensorActionComparison
    (C : HodgeTwoTierTensorComparison.{uO, uR, uS, uH, uI, uJ, uE}
      theta Hlocal Hres) :
    let _ := C.tensorData.admissibleFintype
    let _ := C.tensorData.extraFintype
    HodgeMixedTensorActionComparison theta Hlocal Hres
      (C.tensorData.AdmissibleIndex ⊕ C.tensorData.ExtraIndex) := by
  letI := C.tensorData.admissibleFintype
  letI := C.tensorData.extraFintype
  dsimp
  let SliceData := fun (P : Submodule (IsLocalRing.ResidueField R) C.AmbientLie) =>
    Σ Slice : Submodule (IsLocalRing.ResidueField R) P,
      TransportedClosedPointTangent R S theta Hlocal.local_map Hres
        ≃ₗ[IsLocalRing.ResidueField R] Slice
  let Package := fun (P : Submodule (IsLocalRing.ResidueField R) C.AmbientLie) =>
    { d : SliceData P //
      IsCompl d.1 (LieParabolicSubmodule P C.SiegelParabolicLie) ∧
      C.kodairaSpencer.comp
          (closedPointTangentMap theta Hlocal.local_map Hres) =
        (lieToAmbientQuotient P C.SiegelParabolicLie).comp
          (d.1.subtype.comp d.2.toLinearMap) }
  let targetPackage : Package C.tensorData.targetLie.toSubmodule :=
    ⟨⟨C.SliceLie, C.targetSliceIdentification⟩,
      C.sliceTransverse, C.ambientCompatibility⟩
  let hLie := C.tensorData.locusLieRecovery_toSubmodule
  let locusPackage : Package
      (C.tensorData.locusFamily.infinitesimalStabilizer
        C.ambientRepresentation.toAmbientLinearRepresentation) :=
    hLie.symm ▸ targetPackage
  rcases locusPackage with ⟨⟨SliceLie, targetSliceIdentification⟩,
    sliceTransverse, ambientCompatibility⟩
  exact
    { StandardModule := C.StandardModule
      standardAddCommGroup := C.standardAddCommGroup
      standardModule := C.standardModule
      AmbientLie := C.AmbientLie
      ambientAddCommGroup := C.ambientLieRing.toAddCommGroup
      ambientModule := C.ambientLieAlgebra.toModule
      ambientRepresentation := C.ambientRepresentation.toAmbientLinearRepresentation
      tensorFamily := C.tensorData.locusFamily
      SiegelParabolicLie := C.SiegelParabolicLie
      kodairaSpencer := C.kodairaSpencer
      kodairaSpencer_injective := C.kodairaSpencer_injective
      tangent_cut_out_by_mixed_tensor_action := C.tangent_cut_out_by_locus_tensor_action
      SliceLie := SliceLie
      sliceTransverse := sliceTransverse
      targetSliceIdentification := targetSliceIdentification
      ambientCompatibility := ambientCompatibility }

/-- **Regression for target-Lie recovery — Lemma `lem:tangent`.**  The tensor
family selected by the produced comparison is the full locus family, whose raw
stabilizer is identified with the target Lie algebra by derived recovery. -/
theorem toHodgeMixedTensorActionComparison_tensorLie_eq_targetLie
    (C : HodgeTwoTierTensorComparison.{uO, uR, uS, uH, uI, uJ, uE}
      theta Hlocal Hres) :
    let _ := C.tensorData.admissibleFintype
    let _ := C.tensorData.extraFintype
    C.tensorData.locusFamily.infinitesimalStabilizer
        C.ambientRepresentation.toAmbientLinearRepresentation =
      C.tensorData.targetLie.toSubmodule := by
  letI := C.tensorData.admissibleFintype
  letI := C.tensorData.extraFintype
  exact C.tensorData.locusLieRecovery_toSubmodule

/-- **Regression for the target-Lie quotient map — Lemma `lem:tangent`.**  The
production ambient compatibility is stated using the quotient map attached to
the recovered `targetLie`, rather than the raw locus stabilizer. -/
theorem ambientCompatibility_uses_targetLie
    (C : HodgeTwoTierTensorComparison.{uO, uR, uS, uH, uI, uJ, uE}
      theta Hlocal Hres) :
    C.kodairaSpencer.comp
        (closedPointTangentMap theta Hlocal.local_map Hres) =
      (lieToAmbientQuotient C.tensorData.targetLie.toSubmodule
        C.SiegelParabolicLie).comp
          (C.SliceLie.subtype.comp C.targetSliceIdentification.toLinearMap) :=
  C.ambientCompatibility

/-- The strong special-case two-tier comparison supplies cotangent surjectivity while
keeping the reductivity certificate on the admissible family alone. -/
theorem toCotangentMapSurjective
    (C : HodgeTwoTierTensorComparison.{uO, uR, uS, uH, uI, uJ, uE}
      theta Hlocal Hres) : CotangentMapSurjective theta := by
  letI := C.tensorData.admissibleFintype
  letI := C.tensorData.extraFintype
  exact C.toHodgeMixedTensorActionComparison.toCotangentMapSurjective

end HodgeTwoTierTensorComparison

namespace HodgeCompletedLocalPresentation

/-- **Completed-local equivalence from the strong special-case two-tier comparison —
Lemma `lem:tangent` and Proposition `prop:completed-local`.**  The full locus
family drives tangent equations, while only its admissible tier is bounded. -/
noncomputable def completedLocalEquiv_ofTwoTierTensorComparison
    {O : Type uO} {R : Type uR} {S : Type uS}
    [CommRing O] [CommRing R] [CommRing S]
    [Algebra O R] [Algebra O S]
    (Cohen : CompleteLocalTangentSurjectivityPackage.{uO, uR, uS})
    (theta : R →ₐ[O] S)
    (local_R : IsLocalRing R) (local_S : IsLocalRing S)
    (noetherian_R : IsNoetherianRing R) (noetherian_S : IsNoetherianRing S)
    (domain_R : IsDomain R) (domain_S : IsDomain S)
    (Hlocal : @CompleteLocalRingHypotheses O R S _ _ _ _ _ local_R local_S theta)
    (Hres : @ResidueFieldMapSurjective O R S _ _ _ _ _ local_R local_S theta
      Hlocal.local_map)
    (finiteDimension : ringKrullDim R < ⊤)
    (dimension_eq : ringKrullDim R = ringKrullDim S)
    (comparison : let _ := local_R; let _ := local_S
      HodgeTwoTierTensorComparison.{uO, uR, uS, uH, uI, uJ, uE}
        theta Hlocal Hres) : R ≃ₐ[O] S := by
  letI := comparison.standardAddCommGroup
  letI := comparison.standardModule
  letI := comparison.ambientLieRing
  letI := comparison.ambientLieAlgebra
  letI := comparison.tensorData.admissibleFintype
  letI := comparison.tensorData.extraFintype
  exact completedLocalEquiv_ofMixedTensorActionComparison Cohen theta local_R local_S
    noetherian_R noetherian_S domain_R domain_S Hlocal Hres finiteDimension
    dimension_eq comparison.toHodgeMixedTensorActionComparison

end HodgeCompletedLocalPresentation
end VasiuICM
