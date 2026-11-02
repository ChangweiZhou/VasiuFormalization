import RequestProject.Vasiu.ActualFiniteNativeGlueData
import RequestProject.Vasiu.ActualControlledNativePatchLift
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/- Exact certificate exclusions affect automatic premise suggestions only. -/
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve TwoPatchGroupReflection
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
  {O : (originalPrescribedDrinfeldLimitScheme R).Opens}
  (C : OriginalSaturatedPrincipalCover R i O)
  {U : Scheme} {A : AbelianSchemeCore U}
  {uP : ∀ a : C.Index, Spec (.of (actualLocalizedFullRing R i (C.element a))) ⟶ U}
  {uPair : ∀ a b : C.Index,
    Spec (.of (actualLocalizedFullRing R i (C.element a * C.element b))) ⟶ U}
  {hleft : ∀ a b, Spec.map (CommRingCat.ofHom
    (actualLocalizedFullProductLeft R i (C.element a) (C.element b))) ≫ uP a = uPair a b}
  {hright : ∀ a b, Spec.map (CommRingCat.ofHom
    (actualLocalizedFullProductRight R i (C.element a) (C.element b))) ≫ uP b = uPair a b}
  {M : ∀ a : C.Index, ActualLocalizedAbelianModel R i (C.element a) (A.baseChange (uP a))}
namespace ActualFinitePairWitnesses
variable (W : ActualFinitePairWitnesses R i C.Index C.element A uP uPair hleft hright M)
  (D : W.CommonStage)


/-- This declaration is appended to the checked native GlueData focused bundle.
The target is exactly the pulled-back saturated open, never all of Spec Rj. -/
def schemeControlledNativeStructure : (W.schemeNativeGlueData D).glued ⟶
    actualControlledStageOpen R i O D.stage :=
  Multicoequalizer.desc (W.schemeNativeGlueData D).toGlueData.diagram _
    (W.schemeControlledNativePatchMap C D)
    (fun ab => W.schemeControlledNativePatchMap_compat C D ab.1 ab.2)

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "schemeControlledNativeStructure_patch"

theorem schemeControlledNativeStructure_patch (a : C.Index) :
    (W.schemeNativeGlueData D).ι a ≫ W.schemeControlledNativeStructure C D =
      W.schemeControlledNativePatchMap C D a :=
  Multicoequalizer.π_desc (W.schemeNativeGlueData D).toGlueData.diagram _
    (W.schemeControlledNativePatchMap C D)
    (fun ab => W.schemeControlledNativePatchMap_compat C D ab.1 ab.2) a

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "schemeControlledNativeStructure_patch"

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "schemeControlledNativeStructure_patch_ground"

theorem schemeControlledNativeStructure_patch_ground (a : C.Index) :
    (W.schemeNativeGlueData D).ι a ≫ W.schemeControlledNativeStructure C D ≫
      (actualControlledStageOpen R i O D.stage).ι = W.schemeNativePatchGround D a :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f => f ≫ (actualControlledStageOpen R i O D.stage).ι)
      (W.schemeControlledNativeStructure_patch C D a)).trans
        (W.schemeControlledNativePatchMap_fac C D a))

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "schemeControlledNativeStructure_unique"

theorem schemeControlledNativeStructure_unique
    (f : (W.schemeNativeGlueData D).glued ⟶ actualControlledStageOpen R i O D.stage)
    (hf : ∀ a, (W.schemeNativeGlueData D).ι a ≫ f = W.schemeControlledNativePatchMap C D a) :
    f = W.schemeControlledNativeStructure C D := by
  apply Multicoequalizer.hom_ext
  intro a
  exact (hf a).trans (W.schemeControlledNativeStructure_patch C D a).symm

end ActualFinitePairWitnesses
end VasiuICM.ActualStageAtlas
