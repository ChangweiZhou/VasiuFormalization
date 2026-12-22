import RequestProject.Vasiu.OriginalActualStageBaseChangeColimit
import Mathlib.RingTheory.TensorProduct.Maps

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal original-stage coefficient maps and tensor cocone readbacks. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace VasiuICM.StandardModularUniversalProjectiveCurve

abbrev actualStageRing (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R) :=
  (originalPrescribedDrinfeldRingDiagram R).obj i

noncomputable def actualStageFullAlgebra (R : Type) [CommRing R]
    (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) :=
  (originalPrescribedLevelToLimitRing R i).toAlgebra

noncomputable def actualStageTailAlgebra (R : Type) [CommRing R]
    (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) :=
  ((originalPrescribedDrinfeldRingDiagram R).map j.hom).hom.toAlgebra

variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
local instance : Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) :=
  actualStageFullAlgebra R i
local instance (j : Under i) : Algebra (actualStageRing R i) (actualStageRing R j.right) :=
  actualStageTailAlgebra R i j

def actualStageToFullAlgHom (j : Under i) :
    actualStageRing R j.right →ₐ[actualStageRing R i] originalPrescribedDrinfeldLimitRing R where
  __ := originalPrescribedLevelToLimitRing R j.right
  commutes' x := by
    exact congrArg (fun f : actualStageRing R i ⟶ originalPrescribedDrinfeldLimitRing R => f x)
      (colimit.w (originalPrescribedDrinfeldRingDiagram R) j.hom)

variable (B : Type) [CommRing B] [Algebra (actualStageRing R i) B]

def actualStageTensorToFull (j : Under i) :
    actualStageRing R j.right ⊗[actualStageRing R i] B →ₐ[actualStageRing R i]
      originalPrescribedDrinfeldLimitRing R ⊗[actualStageRing R i] B :=
  Algebra.TensorProduct.map (actualStageToFullAlgHom R i j) (AlgHom.id _ B)

def actualStageTensorIso (j : Under i) :
    (originalStageBaseChangeDiagram R i (CommRingCat.of B)
      (CommRingCat.ofHom (algebraMap (actualStageRing R i) B))).obj j ≅
    CommRingCat.of (actualStageRing R j.right ⊗[actualStageRing R i] B) :=
  (CommRingCat.isPushout_tensorProduct (actualStageRing R i)
    (actualStageRing R j.right) B).isoPushout.symm

def actualStageLimitTensorIso :
    (originalStageBaseChangeCocone R i (CommRingCat.of B)
      (CommRingCat.ofHom (algebraMap (actualStageRing R i) B))).pt ≅
    CommRingCat.of (originalPrescribedDrinfeldLimitRing R ⊗[actualStageRing R i] B) :=
  (CommRingCat.isPushout_tensorProduct (actualStageRing R i)
    (originalPrescribedDrinfeldLimitRing R) B).isoPushout.symm

/-- Both tensor factors retain their literal maps in the native pushout cocone. -/
theorem actualStageTensor_cocone (j : Under i) :
    (actualStageTensorIso R i B j).inv ≫
      (originalStageBaseChangeCocone R i (CommRingCat.of B)
        (CommRingCat.ofHom (algebraMap (actualStageRing R i) B))).ι.app j ≫
      (actualStageLimitTensorIso R i B).hom =
      CommRingCat.ofHom (actualStageTensorToFull R i B j).toRingHom := by
  have hl : pushout.inl _ _ ≫ (actualStageLimitTensorIso R i B).hom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        originalPrescribedDrinfeldLimitRing R →+* originalPrescribedDrinfeldLimitRing R ⊗[actualStageRing R i] B) :=
    (CommRingCat.isPushout_tensorProduct (actualStageRing R i)
      (originalPrescribedDrinfeldLimitRing R) B).inl_isoPushout_inv
  have hr : pushout.inr _ _ ≫ (actualStageLimitTensorIso R i B).hom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
        B →+* originalPrescribedDrinfeldLimitRing R ⊗[actualStageRing R i] B) :=
    (CommRingCat.isPushout_tensorProduct (actualStageRing R i)
      (originalPrescribedDrinfeldLimitRing R) B).inr_isoPushout_inv
  have hjl : pushout.inl _ _ ≫ (actualStageTensorIso R i B j).hom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        actualStageRing R j.right →+* actualStageRing R j.right ⊗[actualStageRing R i] B) :=
    (CommRingCat.isPushout_tensorProduct (actualStageRing R i)
      (actualStageRing R j.right) B).inl_isoPushout_inv
  have hjr : pushout.inr _ _ ≫ (actualStageTensorIso R i B j).hom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
        B →+* actualStageRing R j.right ⊗[actualStageRing R i] B) :=
    (CommRingCat.isPushout_tensorProduct (actualStageRing R i)
      (actualStageRing R j.right) B).inr_isoPushout_inv
  apply (cancel_epi (actualStageTensorIso R i B j).hom).mp
  simp only [Iso.hom_inv_id_assoc]
  apply pushout.hom_ext
  · change pushout.inl _ _ ≫
        pushout.desc ((colimit.ι (originalPrescribedDrinfeldRingDiagram R) j.right) ≫
          pushout.inl _ _) (pushout.inr _ _) _ ≫ _ = _
    rw [pushout.inl_desc_assoc]
    simp only [Category.assoc]
    rw [hl, ← Category.assoc, hjl]
    ext x
    simp [actualStageTensorToFull, actualStageToFullAlgHom,
      originalPrescribedLevelToLimitRing, Algebra.TensorProduct.includeLeftRingHom_apply]
    rfl
  · change pushout.inr _ _ ≫
        pushout.desc ((colimit.ι (originalPrescribedDrinfeldRingDiagram R) j.right) ≫
          pushout.inl _ _) (pushout.inr _ _) _ ≫ _ = _
    rw [pushout.inr_desc_assoc]
    rw [hr, ← Category.assoc, hjr]
    ext x
    simp [actualStageTensorToFull]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualStageToFullAlgHom
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualStageTensor_cocone
