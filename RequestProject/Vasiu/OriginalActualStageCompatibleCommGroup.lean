import RequestProject.Vasiu.OriginalActualStageProperSmoothCommGroup

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/- Actual original-stage group construction. The final actual-stage witness retains original group
compatibility, not just an underlying-scheme base-change isomorphism. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve

structure OriginalActualStageCompatibleCommGroup
    (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
    (A : AbelianSchemeCore (Spec (.of (originalPrescribedDrinfeldLimitRing R)))) where
  stage : ThreeDivisibleUnitDrinfeldLevel R
  above : i ≤ stage
  group : CommGroupSchemeOver (Spec (.of (actualStageRing R stage)))
  proper : IsProper group.hom
  smooth : Smooth group.hom
  fullIso : pullback group.hom
    (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing R stage))) ≅ A.carrier
  fullIso_over : fullIso.inv ≫ pullback.snd _ _ = A.hom
  originalMap : A.carrier ⟶ group.carrier
  originalMap_eq : originalMap = fullIso.inv ≫ pullback.fst _ _
  originalMap_over : originalMap ≫ group.hom = A.hom ≫
    Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing R stage))
  one_readback : Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing R stage)) ≫
    group.one = A.one ≫ originalMap
  inv_readback : originalMap ≫ group.inv = A.inv ≫ originalMap
  mul_readback : pullback.map A.hom A.hom group.hom group.hom originalMap originalMap
      (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing R stage)))
      originalMap_over.symm originalMap_over.symm ≫ group.mul = A.mul ≫ originalMap

end VasiuICM.ActualStageAtlas
namespace VasiuICM.AbelianSchemeCore.OriginalActualTailOperationData
open StandardModularUniversalProjectiveCurve ActualStageAtlas
variable {R : Type} [CommRing R] {b : ThreeDivisibleUnitDrinfeldLevel R}
  {A : AbelianSchemeCore (Spec (.of (originalPrescribedDrinfeldLimitRing R)))}
  {X0 : Scheme} {p0 : X0 ⟶ Spec (.of (actualStageRing R b))}
  {e : pullback p0 (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing R b))) ≅ A.carrier}
  {he : e.inv ≫ pullback.snd _ _ = A.hom} {j : (Under b)ᵒᵖ}
  (O : A.OriginalActualTailOperationData p0 e he j)

def compatibleActualStageGroup [IsProper p0] [Smooth p0] :
    OriginalActualStageCompatibleCommGroup R b A where
  stage := j.unop.right
  above := leOfHom j.unop.hom
  group := O.actualTailCommGroup
  proper := O.actualTailCommGroup_isProper
  smooth := O.actualTailCommGroup_smooth
  fullIso := O.actualTailCommGroupFullIso
  fullIso_over := O.actualTailCommGroupFullIso_over
  originalMap := originalToActualTailStage A p0 e j
  originalMap_eq := by
    change e.inv ≫ actualTailBaseChangeProjection p0 j =
      e.inv ≫ (actualTailBaseChangeProjection_isPullback p0 j).isoPullback.hom ≫ pullback.fst _ _
    rw [IsPullback.isoPullback_hom_fst]
  originalMap_over := originalToActualTailStage_over A p0 e he j
  one_readback := by
    simpa only [actualTailCommGroup,originalToActualTailStage,Category.assoc] using! O.one_full_readback
  inv_readback := by
    have h := congrArg (fun f => e.inv ≫ f) O.inv_full_readback
    simpa only [actualTailCommGroup,originalToActualTailStage,Category.assoc,
      Iso.inv_hom_id_assoc] using h
  mul_readback := by
    exact mul_canonicalPair_readback A p0 e he j O
end VasiuICM.AbelianSchemeCore.OriginalActualTailOperationData
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve

/-- All group operations and their original readbacks survive final packaging.
No geometric-connectedness conclusion is included. -/
theorem nonempty_originalActualStageCompatibleCommGroup
    (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
    (A : AbelianSchemeCore (Spec (.of (originalPrescribedDrinfeldLimitRing R)))) :
    Nonempty (OriginalActualStageCompatibleCommGroup R i A) := by
  obtain ⟨b,hib,X0,p0,e,hproper,hsmooth,hfp,hqc,hqs,he⟩ :=
    exists_originalActualStage_properSmoothSchemeModel R i A
  letI := hproper
  letI := hsmooth
  letI := hfp
  letI := hqc
  letI := hqs
  obtain ⟨j,⟨O⟩⟩ := A.exists_original_common_actualTail_operations p0 e he
  let M := O.compatibleActualStageGroup
  exact ⟨{ M with above := hib.trans M.above }⟩
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.AbelianSchemeCore.OriginalActualTailOperationData.compatibleActualStageGroup
#print axioms VasiuICM.ActualStageAtlas.nonempty_originalActualStageCompatibleCommGroup
