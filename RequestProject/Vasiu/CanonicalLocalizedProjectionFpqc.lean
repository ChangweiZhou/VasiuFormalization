import RequestProject.Vasiu.ActualLocalizedIdentityRefinement
import RequestProject.Vasiu.ActualLocalizedFaithfullyFlat
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
 theorem actualLocalizedCanonicalProjection_fpqc (R : Type) [CommRing R]
    (i : ThreeDivisibleUnitDrinfeldLevel R) (s : actualStageRing R i) (m : Under i) :
    Flat (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i s m))) ∧
    Surjective (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i s m))) ∧
    QuasiCompact (Spec.map (CommRingCat.ofHom (actualLocalizedStageToFull R i s m))) := by
  obtain ⟨hf,hs,hq⟩ := actualLocalizedLaterProjection_fpqc R i s m
    (actualLocalizedIdentityIndex R i m)
  letI := hf
  letI := hs
  letI := hq
  rw [← actualLocalizedIdentitySpecIso_full R i s m]
  exact ⟨inferInstance,inferInstance,inferInstance⟩
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedCanonicalProjection_fpqc
