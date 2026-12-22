import RequestProject.Vasiu.OriginalActualStageProperSchemeModel
import RequestProject.Reuse.FaithfulAffineBaseSmoothness

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Proper and smooth model at the very same genuine original stage supplied
by the proper-model theorem. No new stage or replacement pullback is chosen. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve

theorem exists_originalActualStage_properSmoothSchemeModel
    (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
    (A : AbelianSchemeCore (Spec (.of (originalPrescribedDrinfeldLimitRing R)))) :
    ∃ j : ThreeDivisibleUnitDrinfeldLevel R, i ≤ j ∧
      ∃ (X : Scheme) (f : X ⟶ Spec (.of (actualStageRing R j)))
        (e : pullback f (Spec.map (CommRingCat.ofHom (originalPrescribedLevelToLimitRing R j))) ≅ A.carrier),
        IsProper f ∧ Smooth f ∧ LocallyOfFinitePresentation f ∧ QuasiCompact f ∧ QuasiSeparated f ∧
        e.inv ≫ pullback.snd _ _ = A.hom := by
  obtain ⟨j,hj,X,f,e,hproper,hfp,hqc,hqs,he⟩ :=
    exists_originalActualStage_properSchemeModel R i A
  letI := actualStageFullAlgebra R j
  letI : Module.FaithfullyFlat (actualStageRing R j)
      (originalPrescribedDrinfeldLimitRing R) := actualStageGround_faithfullyFlat R j
  exact ⟨j,hj,X,f,e,hproper,smooth_of_faithful_affine_abelian_baseChange f A e he,
    hfp,hqc,hqs,he⟩
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.exists_originalActualStage_properSmoothSchemeModel
