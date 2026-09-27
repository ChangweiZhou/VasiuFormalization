import RequestProject.Vasiu.StandardModularVa3CorrectedProducer
import RequestProject.Conditional.TwoGraphFpqcTorsor

/-!
# The Mumford-descended component is the actual Hodge-cover model, and its map
to the ambient model is the actual cover morphism

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the selected integral component `C''_p`
  of the auxiliary source model, its Galois descent, and the descended morphism
  `𝒞_p ⟶ 𝓜_{O_(v₂)}`.
* `Va3_src/Va3_2003.tex`, 6.1.2: the Hodge-cover model `𝓜₁` and the integral,
  étale, surjective morphism `ν₁ : 𝓜₁ ⟶ 𝓜`.

## What is proved here

At the actual modular production index Va3's reflex-generated Galois extension
is trivial, so the descended component *is* the selected source component,
which is the whole auxiliary source model, which is the base change of the
actual Hodge-cover model along an invertible arithmetic base map.  This module
makes that chain explicit and transports the three geometric properties of
`ν₁` to the descended morphism:

* `descendedComponentIsoCoverModel` — the integral isomorphism
  `𝒞_p ≅ 𝓜₁` of Step 1, compatible with the structure morphisms and with the
  descended morphism to the ambient model;
* `descendedToAmbient_eq_toTargetAmbient` — the descended morphism is the
  component-to-ambient morphism itself (the descent projection is the
  identity);
* `etale_descendedToAmbient`, `surjective_descendedToAmbient` — the descended
  morphism `𝒞_p ⟶ 𝓜_{O_(v₂)}` is étale and surjective, because it is the
  base change of `ν₁` along an invertible arithmetic base map, composed with an
  isomorphism.  Together with the already proved
  `Va3EffectiveGaloisComponentDescent.descendedToAmbient_integral` this is
  exactly the geometric situation of Va3 6.1.2, now available on the
  Mumford-descended component.

No identification with the concrete finite level-three model is used or
asserted anywhere in this module.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM

namespace StandardModularActualProduction

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularExactGenericObjects StandardModularExactGenericPackage
open StandardModularActualGenericBoundary StandardModularActualExactPresentation
open StandardModularActualCoverNormalization
open StandardModularVa3GenericBoundaryComponent
open Va3EffectiveGaloisComponentDescent

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

namespace ActualModularProductionInput

variable {five_le_p : 5 ≤ p} (M : ActualModularProductionInput p hp five_le_p)

/-! ## 1. The normalization morphism of the carrier is the actual cover morphism -/

/-- The transfer carrier's normalization morphism is the constructed relative
normalization of [Va3, 6.1.2]. -/
theorem transferData_coverNormalization :
    M.transferData.coverNormalization =
      coverNormalizationMorphism
        (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) five_le_p
        M.baseModel M.baseModel_isICM := rfl

/-- **The carrier's normalization morphism is étale**: it differs from the
source's actual cover morphism `ν₁` by an isomorphism over `𝓜`
(`exists_iso_coverNormalizationModel`), and `ν₁` is étale by [Va3, 6.1.2]. -/
theorem etale_transferData_coverNormalization :
    Etale M.transferData.coverNormalization := by
  obtain ⟨e, he⟩ := M.coverPresentation.exists_iso_coverNormalizationModel
  haveI : Etale M.coverPresentation.toBase := M.toBase_etale
  have h : M.transferData.coverNormalization = e.hom ≫ M.coverPresentation.toBase := by
    rw [transferData_coverNormalization, ← he]
  rw [h]
  infer_instance

/-- **The carrier's normalization morphism is surjective**, by the same
comparison with the source's actual cover morphism `ν₁`. -/
theorem surjective_transferData_coverNormalization :
    Surjective M.transferData.coverNormalization := by
  obtain ⟨e, he⟩ := M.coverPresentation.exists_iso_coverNormalizationModel
  haveI : Surjective M.coverPresentation.toBase := M.toBase_surjective
  have h : M.transferData.coverNormalization = e.hom ≫ M.coverPresentation.toBase := by
    rw [transferData_coverNormalization, ← he]
  rw [h]
  infer_instance

/-- Its base change to the target reflex prime is étale. -/
theorem etale_coverNormalizationOverTargetPrime :
    Etale M.transferData.coverNormalizationOverTargetPrime :=
  MorphismProperty.of_isPullback (P := @Etale)
    M.transferData.coverNormalizationOverTargetPrime_isPullback
    M.etale_transferData_coverNormalization

/-- Its base change to the target reflex prime is surjective. -/
theorem surjective_coverNormalizationOverTargetPrime :
    Surjective M.transferData.coverNormalizationOverTargetPrime :=
  M.transferData.coverNormalizationOverTargetPrime_surjective

/-- `𝓜₁ ⟶ M` is étale: the all-level cover of the production datum is the identity. -/
theorem etale_coverAllLevelToBase : Etale M.transferData.coverAllLevelToBase := by
  haveI := M.etale_transferData_coverNormalization
  change Etale (M.transferData.coverAllLevel.proj ≫ M.transferData.coverNormalization)
  infer_instance

/-- Its base change to the target reflex prime is étale. -/
theorem etale_coverAllLevelToBaseOverTargetPrime :
    Etale M.transferData.coverAllLevelToBaseOverTargetPrime :=
  MorphismProperty.of_isPullback (P := @Etale)
    M.transferData.coverAllLevelToBaseOverTargetPrime_isPullback
    M.etale_coverAllLevelToBase

/-- Its base change to the target reflex prime is surjective. -/
theorem surjective_coverAllLevelToBaseOverTargetPrime :
    Surjective M.transferData.coverAllLevelToBaseOverTargetPrime :=
  MorphismProperty.of_isPullback (P := @Surjective)
    M.transferData.coverAllLevelToBaseOverTargetPrime_isPullback (by
      haveI := M.surjective_transferData_coverNormalization
      change Surjective (M.transferData.coverAllLevel.proj ≫ M.transferData.coverNormalization)
      infer_instance)

/-! ## 2. The selected component is the base change of the cover model -/

/-- Over the trivial reflex-generated Galois base, the comparison of the
auxiliary source model with the target-prime base change of the Hodge-cover
model is an isomorphism: it is the pullback of the identity base map. -/
theorem isIso_sourceModelToCoverModelOverTargetPrime :
    IsIso ((StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase
      M.transferData).sourceModelToCoverModelOverTargetPrime) := by
  haveI : IsIso ((StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase
      M.transferData).base.baseMap) := by
    show IsIso (𝟙 (ICMGeometry.baseScheme M.transferData.targetPrime.localRing))
    infer_instance
  exact IsPullback.isIso_fst_of_isIso
    ((StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase
      M.transferData).sourceModelToCoverModelOverTargetPrime_isPullback)

/-- The selected integral component is the whole auxiliary source model: its
inclusion is the identity. -/
theorem sourceComponent_inclusion_eq_id :
    M.va3SourceIntegralComponentI.sourceComponent.inclusion =
      𝟙 M.va3SourceIntegralComponentI.sourceComponent.carrier := rfl

/-- **Step 1, first half**: the selected integral component maps isomorphically
to the target-prime base change of the Hodge-cover model. -/
theorem isIso_toCoverModelOverTargetPrime :
    IsIso M.va3SourceIntegralComponentI.toCoverModelOverTargetPrime := by
  haveI := M.isIso_sourceModelToCoverModelOverTargetPrime
  have h : M.va3SourceIntegralComponentI.toCoverModelOverTargetPrime =
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase
        M.transferData).sourceModelToCoverModelOverTargetPrime := by
    rw [Va3SourceIntegralComponent.toCoverModelOverTargetPrime,
      M.sourceComponent_inclusion_eq_id, Category.id_comp]
  rw [h]
  infer_instance

/-! ## 3. The descended morphism to the ambient model -/

/-- Over the trivial Galois base the descent projection is the identity, so the
descended morphism to the ambient model is the component-to-ambient morphism
itself. -/
theorem descendedToAmbient_eq_toTargetAmbient
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility) :
    (M.va3EffectiveGaloisComponentDescentQ K).descendedToAmbient
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K =
      M.va3SourceIntegralComponentI.toTargetAmbientOverExtension := by
  have h := (M.va3EffectiveGaloisComponentDescentQ K).projection_descendedToAmbient
    M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K
  simpa only [show (M.va3EffectiveGaloisComponentDescentQ K).projection =
      𝟙 (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent.carrier from rfl,
    Category.id_comp] using h

/-- **Step 1**: the descended morphism `𝒞_p ⟶ 𝓜_{O_(v₂)}` is the target-prime
base change of the actual Hodge-cover morphism `ν₁`, precomposed with an
isomorphism. -/
theorem descendedToAmbient_eq
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility) :
    (M.va3EffectiveGaloisComponentDescentQ K).descendedToAmbient
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K =
      M.va3SourceIntegralComponentI.toCoverModelOverTargetPrime ≫
        M.transferData.coverAllLevelToBaseOverTargetPrime := by
  rw [M.descendedToAmbient_eq_toTargetAmbient K,
    Va3SourceIntegralComponent.toCoverModelOverTargetPrime_comp_normalization]

/-- **The descended morphism is étale** — [Va3, 6.1.2] transported to the
Mumford-descended component. -/
theorem etale_descendedToAmbient
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility) :
    Etale ((M.va3EffectiveGaloisComponentDescentQ K).descendedToAmbient
      M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K) := by
  haveI := M.isIso_toCoverModelOverTargetPrime
  haveI : Etale M.transferData.coverAllLevelToBaseOverTargetPrime :=
    M.etale_coverAllLevelToBaseOverTargetPrime
  rw [M.descendedToAmbient_eq K]
  infer_instance

/-- **The descended morphism is surjective** — [Va3, 6.1.2] transported to the
Mumford-descended component. -/
theorem surjective_descendedToAmbient
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility) :
    Surjective ((M.va3EffectiveGaloisComponentDescentQ K).descendedToAmbient
      M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K) := by
  haveI := M.isIso_toCoverModelOverTargetPrime
  haveI : Surjective M.transferData.coverAllLevelToBaseOverTargetPrime :=
    M.surjective_coverAllLevelToBaseOverTargetPrime
  rw [M.descendedToAmbient_eq K]
  infer_instance

/-- **The descended morphism is flat**, being étale. -/
theorem flat_descendedToAmbient
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility) :
    Flat ((M.va3EffectiveGaloisComponentDescentQ K).descendedToAmbient
      M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K) := by
  haveI := M.etale_descendedToAmbient K
  infer_instance

/-- **The descended morphism is a Vasiu pro-étale cover** — the
Deligne-continuity clause of Va3 6.2.3, for the realization of the compact
quotient by the actual ambient model. -/
theorem descendedToAmbient_isVasiuProEtaleCover
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility) :
    ProEtale.IsVasiuProEtaleCover
      ((M.va3EffectiveGaloisComponentDescentQ K).descendedToAmbient
        M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K) :=
  ProEtale.isVasiuProEtaleCover_of_etale_surjective _
    (M.etale_descendedToAmbient K) (M.surjective_descendedToAmbient K)

/-! ## 4. The integral isomorphism `𝒞_p ≅ 𝓜₁` -/

/-- **Step 1, the integral identification of Va3 6.2.3's component `𝒞_p` with
the actual Hodge-cover model `𝓜₁`.**

Informal source: [Va3, Lemma 6.2.3] (the selected integral component of the
auxiliary source model) together with [Va3, 6.1.2] (the Hodge-cover model).

The chain is: the descended component is the selected source component
(`trivialGaloisBase_effectiveDescent`), which is the whole auxiliary source
model, which is the base change of the carrier's cover model along the
invertible arithmetic base map, and the carrier's cover model is the
constructed normalization, which is isomorphic over `𝓜` to the source's actual
`𝓜₁` (`exists_iso_coverNormalizationModel`).  No abstract comparison hypothesis
is introduced, and the concrete finite level-three model plays no role. -/
def descendedComponentIsoCoverModel
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility) :
    (M.va3EffectiveGaloisComponentDescentQ K).descendedComponent.carrier ≅
      M.coverPresentation.model.carrier :=
  haveI := M.isIso_toCoverModelOverTargetPrime
  haveI := StandardModularVa3Arithmetic.arithmeticBaseMap_isIso M.transferData
  (asIso M.va3SourceIntegralComponentI.toCoverModelOverTargetPrime).trans
    ((StandardModularVa3K0Clause.pullbackIsoOfIsIsoRight
        M.transferData.coverAllLevel.structureMorphism
        M.transferData.arithmeticBaseMap.baseMap).symm.trans
      ((asIso M.transferData.coverAllLevel.proj).trans
        (Classical.choose M.coverPresentation.exists_iso_coverNormalizationModel)))

/-- The identification of Step 1 is compatible with the two morphisms to the
ambient model: composed with the actual cover morphism `ν₁` it is the descended
morphism followed by the base-change projection of the ambient model. -/
theorem descendedComponentIsoCoverModel_toBase
    (K : M.va3SourceIntegralComponentI.BaseChangeCompatibility) :
    (M.descendedComponentIsoCoverModel K).hom ≫ M.coverPresentation.toBase =
      (M.va3EffectiveGaloisComponentDescentQ K).descendedToAmbient
          M.va3SourceIntegralComponentI M.va3SourceExtensionDataA K ≫
        Limits.pullback.fst M.baseModel.structureMorphism
          (Spec.map (CommRingCat.ofHom M.transferData.localizationHom)) := by
  haveI := M.isIso_toCoverModelOverTargetPrime
  haveI := StandardModularVa3Arithmetic.arithmeticBaseMap_isIso M.transferData
  have he := Classical.choose_spec M.coverPresentation.exists_iso_coverNormalizationModel
  have hhom : (M.descendedComponentIsoCoverModel K).hom =
      M.va3SourceIntegralComponentI.toCoverModelOverTargetPrime ≫
        Limits.pullback.fst M.transferData.coverAllLevel.structureMorphism
          M.transferData.arithmeticBaseMap.baseMap ≫ M.transferData.coverAllLevel.proj ≫
        (Classical.choose M.coverPresentation.exists_iso_coverNormalizationModel).hom := by
    rfl
  rw [hhom, M.descendedToAmbient_eq K]
  simp only [Category.assoc, he]
  exact congrArg (M.va3SourceIntegralComponentI.toCoverModelOverTargetPrime ≫ ·)
    M.transferData.coverAllLevelToBaseOverTargetPrime_isPullback.w

end ActualModularProductionInput

end StandardModularActualProduction

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.etale_descendedToAmbient
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.surjective_descendedToAmbient
#print axioms
  VasiuICM.StandardModularActualProduction.ActualModularProductionInput.descendedComponentIsoCoverModel_toBase
