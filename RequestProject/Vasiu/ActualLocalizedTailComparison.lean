import RequestProject.Vasiu.OriginalActualStageScalarMapTransport
import Mathlib.RingTheory.Localization.BaseChange

/- Actual original stages localized at the images of ONE
chosen element. The native arbitrary-C pushout colimit is retained exactly;
localization identifications have literal numerator and cocone readbacks. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
local instance localizedTailFullAlgebra :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) := actualStageFullAlgebra R i
local instance localizedTailStageAlgebra (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (s : actualStageRing R i)

abbrev actualLocalizedStageRing (j : Under i) :=
  Localization.Away (algebraMap (actualStageRing R i) (actualStageRing R j.right) s)
abbrev actualLocalizedFullRing :=
  Localization.Away (algebraMap (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) s)

def actualLocalizedStageTensorEquiv (j : Under i) :
    actualStageRing R j.right ⊗[actualStageRing R i] Localization.Away s
      ≃ₐ[actualStageRing R j.right] actualLocalizedStageRing R i s j :=
  IsLocalization.Away.tensorEquiv (actualStageRing R j.right) s (Localization.Away s)

def actualLocalizedFullTensorEquiv :
    originalPrescribedDrinfeldLimitRing R ⊗[actualStageRing R i] Localization.Away s
      ≃ₐ[originalPrescribedDrinfeldLimitRing R] actualLocalizedFullRing R i s :=
  IsLocalization.Away.tensorEquiv (originalPrescribedDrinfeldLimitRing R) s (Localization.Away s)

@[simp] theorem actualLocalizedStageTensorEquiv_numerator (j : Under i)
    (x : actualStageRing R j.right) :
    actualLocalizedStageTensorEquiv R i s j (x ⊗ₜ (1 : Localization.Away s)) =
      algebraMap _ (actualLocalizedStageRing R i s j) x :=
  (actualLocalizedStageTensorEquiv R i s j).commutes x

@[simp] theorem actualLocalizedFullTensorEquiv_numerator
    (x : originalPrescribedDrinfeldLimitRing R) :
    actualLocalizedFullTensorEquiv R i s (x ⊗ₜ (1 : Localization.Away s)) =
      algebraMap _ (actualLocalizedFullRing R i s) x :=
  (actualLocalizedFullTensorEquiv R i s).commutes x

/-- The original native pushout stage, identified with the actual localization. -/
def actualLocalizedStageIso (j : Under i) :
    (originalStageBaseChangeDiagram R i (.of (Localization.Away s))
      (CommRingCat.ofHom (algebraMap (actualStageRing R i) (Localization.Away s)))).obj j ≅
      CommRingCat.of (actualLocalizedStageRing R i s j) :=
  actualStageTensorIso R i (Localization.Away s) j ≪≫
    (actualLocalizedStageTensorEquiv R i s j).toRingEquiv.toCommRingCatIso

def actualLocalizedFullIso :
    (originalStageBaseChangeCocone R i (.of (Localization.Away s))
      (CommRingCat.ofHom (algebraMap (actualStageRing R i) (Localization.Away s)))).pt ≅
      CommRingCat.of (actualLocalizedFullRing R i s) :=
  actualStageLimitTensorIso R i (Localization.Away s) ≪≫
    (actualLocalizedFullTensorEquiv R i s).toRingEquiv.toCommRingCatIso

/-- This is the unique localization hom extending the actual full-stage map;
its numerator readback below fixes that interpretation independently of tensors. -/
def actualLocalizedStageToFull (j : Under i) :
    actualLocalizedStageRing R i s j →+* actualLocalizedFullRing R i s :=
  (actualLocalizedFullTensorEquiv R i s).toRingHom.comp
    ((actualStageTensorToFull R i (Localization.Away s) j).toRingHom.comp
      (actualLocalizedStageTensorEquiv R i s j).symm.toRingHom)

theorem actualLocalizedStageToFull_tensor (j : Under i)
    (x : actualStageRing R j.right ⊗[actualStageRing R i] Localization.Away s) :
    actualLocalizedStageToFull R i s j (actualLocalizedStageTensorEquiv R i s j x) =
      actualLocalizedFullTensorEquiv R i s (actualStageTensorToFull R i (Localization.Away s) j x) := by
  change actualLocalizedFullTensorEquiv R i s
    (actualStageTensorToFull R i (Localization.Away s) j
      ((actualLocalizedStageTensorEquiv R i s j).symm
        (actualLocalizedStageTensorEquiv R i s j x))) = _
  rw [AlgEquiv.symm_apply_apply]

@[simp] theorem actualLocalizedStageToFull_numerator (j : Under i)
    (x : actualStageRing R j.right) :
    actualLocalizedStageToFull R i s j (algebraMap _ (actualLocalizedStageRing R i s j) x) =
      algebraMap _ (actualLocalizedFullRing R i s) (originalPrescribedLevelToLimitRing R j.right x) := by
  rw [← actualLocalizedStageTensorEquiv_numerator R i s j x,
    actualLocalizedStageToFull_tensor]
  change actualLocalizedFullTensorEquiv R i s
    (actualStageToFullAlgHom R i j x ⊗ₜ (1 : Localization.Away s)) = _
  exact actualLocalizedFullTensorEquiv_numerator R i s _

/-- Native colimit cocone readback, with no supplied colimit hypothesis. -/
theorem actualLocalizedStage_cocone (j : Under i) :
    (actualLocalizedStageIso R i s j).inv ≫
      (originalStageBaseChangeCocone R i (.of (Localization.Away s))
        (CommRingCat.ofHom (algebraMap (actualStageRing R i) (Localization.Away s)))).ι.app j ≫
      (actualLocalizedFullIso R i s).hom =
      CommRingCat.ofHom (actualLocalizedStageToFull R i s j) := by
  have h := congrArg (fun v =>
    (actualLocalizedStageTensorEquiv R i s j).toRingEquiv.toCommRingCatIso.inv ≫ v ≫
    (actualLocalizedFullTensorEquiv R i s).toRingEquiv.toCommRingCatIso.hom)
    (actualStageTensor_cocone R i (Localization.Away s) j)
  simpa only [actualLocalizedStageIso,actualLocalizedFullIso,Iso.trans_inv,Iso.trans_hom,
    Category.assoc] using! h

/-- Actual later-stage map, transported through the exact localization tensor
identifications; no stage-injectivity assumption is used. -/
def actualLocalizedStageTransition {j k : Under i} (h : j ⟶ k) :
    actualLocalizedStageRing R i s j →+* actualLocalizedStageRing R i s k :=
  (actualLocalizedStageTensorEquiv R i s k).toRingHom.comp
    ((actualStageTensorTransition R i (Localization.Away s) h).toRingHom.comp
      (actualLocalizedStageTensorEquiv R i s j).symm.toRingHom)

theorem actualLocalizedStageTransition_tensor {j k : Under i} (h : j ⟶ k)
    (x : actualStageRing R j.right ⊗[actualStageRing R i] Localization.Away s) :
    actualLocalizedStageTransition R i s h (actualLocalizedStageTensorEquiv R i s j x) =
      actualLocalizedStageTensorEquiv R i s k (actualStageTensorTransition R i (Localization.Away s) h x) := by
  change actualLocalizedStageTensorEquiv R i s k
    (actualStageTensorTransition R i (Localization.Away s) h
      ((actualLocalizedStageTensorEquiv R i s j).symm
        (actualLocalizedStageTensorEquiv R i s j x))) = _
  rw [AlgEquiv.symm_apply_apply]

@[simp] theorem actualLocalizedStageTransition_numerator {j k : Under i} (h : j ⟶ k)
    (x : actualStageRing R j.right) :
    actualLocalizedStageTransition R i s h (algebraMap _ (actualLocalizedStageRing R i s j) x) =
      algebraMap _ (actualLocalizedStageRing R i s k)
        (((originalPrescribedDrinfeldRingDiagram R).map h.right) x) := by
  rw [← actualLocalizedStageTensorEquiv_numerator R i s j x,
    actualLocalizedStageTransition_tensor]
  change actualLocalizedStageTensorEquiv R i s k
    (actualStageTailAlgHom R i h x ⊗ₜ (1 : Localization.Away s)) = _
  exact actualLocalizedStageTensorEquiv_numerator R i s k _

theorem actualLocalizedStageTransition_full {j k : Under i} (h : j ⟶ k) :
    (actualLocalizedStageToFull R i s k).comp (actualLocalizedStageTransition R i s h) =
      actualLocalizedStageToFull R i s j := by
  apply RingHom.ext
  intro y
  obtain ⟨x,rfl⟩ := (actualLocalizedStageTensorEquiv R i s j).surjective y
  change actualLocalizedStageToFull R i s k
    (actualLocalizedStageTransition R i s h (actualLocalizedStageTensorEquiv R i s j x)) = _
  rw [actualLocalizedStageTransition_tensor,actualLocalizedStageToFull_tensor,
    actualLocalizedStageToFull_tensor]
  exact congrArg (actualLocalizedFullTensorEquiv R i s)
    (DFunLike.congr_fun (actualStageTensorTransition_full R i (Localization.Away s) h) x)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedStage_cocone
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedStageToFull_numerator
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualLocalizedStageTransition_full
