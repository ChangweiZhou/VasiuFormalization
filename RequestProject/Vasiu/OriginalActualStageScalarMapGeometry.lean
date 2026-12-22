import RequestProject.Vasiu.OriginalActualStageTensorComparison
import RequestProject.Vasiu.OriginalActualStageProjectionFpqc
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Exact coefficient/scalar-map pushout squares and fpqc reflection of
original overlap open immersions. No Cartesian square is an input. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
section RingGeometry
variable (D E F : Type) [CommRing D] [CommRing E] [CommRing F]
  [Algebra D E] [Algebra D F] (a : E →ₐ[D] F)
variable (B : Type) [CommRing B] [Algebra D B]

/-- The literal left-factor tensor map gives a base-change square. -/
theorem scalarTensor_coefficient_isPushout :
    IsPushout (CommRingCat.ofHom a.toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[D] B))
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : F →+* F ⊗[D] B))
      (CommRingCat.ofHom (Algebra.TensorProduct.map a (AlgHom.id D B)).toRingHom) := by
  let tau := CommRingCat.ofHom (Algebra.TensorProduct.map a (AlgHom.id D B)).toRingHom
  let rE := CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : B →+* E ⊗[D] B)
  have hbase : CommRingCat.ofHom (algebraMap D E) ≫ CommRingCat.ofHom a.toRingHom =
      CommRingCat.ofHom (algebraMap D F) := by
    ext x
    exact a.commutes x
  have hr : rE ≫ tau =
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : B →+* F ⊗[D] B) := by
    ext x
    change a 1 ⊗ₜ[D] x = 1 ⊗ₜ[D] x
    rw [map_one]
  have hs : CommRingCat.ofHom a.toRingHom ≫
      CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : F →+* F ⊗[D] B) =
      CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[D] B) ≫ tau := by
    ext x
    rfl
  have H : IsPushout
      (CommRingCat.ofHom (algebraMap D E) ≫ CommRingCat.ofHom a.toRingHom)
      (CommRingCat.ofHom (algebraMap D B))
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : F →+* F ⊗[D] B))
      (rE ≫ tau) := by
    rw [hbase,hr]
    exact CommRingCat.isPushout_tensorProduct D F B
  exact H.of_left hs (CommRingCat.isPushout_tensorProduct D E B)

variable (A : Type) [CommRing A] [Algebra D A]
variable (f0 : E ⊗[D] A →ₐ[E] E ⊗[D] B)
  (f : F ⊗[D] A →ₐ[F] F ⊗[D] B)
  (hf : (Algebra.TensorProduct.map a (AlgHom.id D B)).comp (f0.restrictScalars D) =
    (f.restrictScalars D).comp (Algebra.TensorProduct.map a (AlgHom.id D A)))

include hf

/-- A scalar-linear map with exact full readback is genuinely Cartesian on Spec. -/
theorem scalarTensor_map_isPushout :
    IsPushout (CommRingCat.ofHom f0.toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.map a (AlgHom.id D A)).toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.map a (AlgHom.id D B)).toRingHom)
      (CommRingCat.ofHom f.toRingHom) := by
  let lA := CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[D] A)
  let lB := CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : E →+* E ⊗[D] B)
  let rA := CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : F →+* F ⊗[D] A)
  let rB := CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : F →+* F ⊗[D] B)
  have h0 : lA ≫ CommRingCat.ofHom f0.toRingHom = lB := by
    ext x
    exact f0.commutes x
  have h1 : rA ≫ CommRingCat.ofHom f.toRingHom = rB := by
    ext x
    exact f.commutes x
  have hs : CommRingCat.ofHom f0.toRingHom ≫
      CommRingCat.ofHom (Algebra.TensorProduct.map a (AlgHom.id D B)).toRingHom =
      CommRingCat.ofHom (Algebra.TensorProduct.map a (AlgHom.id D A)).toRingHom ≫
      CommRingCat.ofHom f.toRingHom := by
    apply CommRingCat.hom_ext
    exact congrArg AlgHom.toRingHom hf
  have H : IsPushout (lA ≫ CommRingCat.ofHom f0.toRingHom)
      (CommRingCat.ofHom a.toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.map a (AlgHom.id D B)).toRingHom)
      (rA ≫ CommRingCat.ofHom f.toRingHom) := by
    rw [h0,h1]
    exact (scalarTensor_coefficient_isPushout D E F a B).flip
  exact H.of_left hs (scalarTensor_coefficient_isPushout D E F a A).flip

end RingGeometry
namespace StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
local instance actualStageGeometryFullAlgebra : Algebra (actualStageRing R i) (originalPrescribedDrinfeldLimitRing R) :=
  actualStageFullAlgebra R i
local instance actualStageGeometryTailAlgebra (j : Under i) : Algebra (actualStageRing R i) (actualStageRing R j.right) :=
  actualStageTailAlgebra R i j

/-- Actual overlap coefficient projection is fpqc by literal base change. -/
theorem actualStageTensorToFull_Spec_fpqc
    (B : Type) [CommRing B] [Algebra (actualStageRing R i) B] (j : Under i) :
    Surjective (Spec.map (CommRingCat.ofHom (actualStageTensorToFull R i B j).toRingHom)) ∧
    Flat (Spec.map (CommRingCat.ofHom (actualStageTensorToFull R i B j).toRingHom)) ∧
    QuasiCompact (Spec.map (CommRingCat.ofHom (actualStageTensorToFull R i B j).toRingHom)) := by
  have H := isPullback_SpecMap_of_isPushout _ _ _ _
    (scalarTensor_coefficient_isPushout (actualStageRing R i) (actualStageRing R j.right)
      (originalPrescribedDrinfeldLimitRing R) (actualStageToFullAlgHom R i j) B)
  have hp := originalPrescribedLimitProjection_fpqc R j.right
  have ht1 := MorphismProperty.of_isPullback (P := @Surjective) H hp.2.1
  have ht2 := MorphismProperty.of_isPullback (P := @Flat) H hp.1
  have ht3 := MorphismProperty.of_isPullback (P := @QuasiCompact) H hp.2.2
  exact ⟨ht1,ht2,ht3⟩


variable (A B : Type) [CommRing A] [CommRing B]
  [Algebra (actualStageRing R i) A] [Algebra (actualStageRing R i) B]
  (j : Under i)
  (f0 : actualStageRing R j.right ⊗[actualStageRing R i] A →ₐ[actualStageRing R j.right]
    actualStageRing R j.right ⊗[actualStageRing R i] B)
  (f : originalPrescribedDrinfeldLimitRing R ⊗[actualStageRing R i] A →ₐ[
    originalPrescribedDrinfeldLimitRing R] originalPrescribedDrinfeldLimitRing R ⊗[actualStageRing R i] B)
  (hf : (actualStageTensorToFull R i B j).comp (f0.restrictScalars (actualStageRing R i)) =
    (f.restrictScalars (actualStageRing R i)).comp (actualStageTensorToFull R i A j))

include hf

theorem actualStageScalarMap_Spec_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (actualStageTensorToFull R i B j).toRingHom))
      (Spec.map (CommRingCat.ofHom f.toRingHom))
      (Spec.map (CommRingCat.ofHom f0.toRingHom))
      (Spec.map (CommRingCat.ofHom (actualStageTensorToFull R i A j).toRingHom)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _
    (scalarTensor_map_isPushout (actualStageRing R i) (actualStageRing R j.right)
      (originalPrescribedDrinfeldLimitRing R) (actualStageToFullAlgHom R i j) B A f0 f hf)

/-- No extra index enlargement: actual full overlap openness reflects fpqc. -/
theorem actualStageScalarMap_isOpenImmersion
    (ho : IsOpenImmersion (Spec.map (CommRingCat.ofHom f.toRingHom))) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom f0.toRingHom)) := by
  have hp := actualStageTensorToFull_Spec_fpqc R i A j
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := @IsOpenImmersion) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (actualStageScalarMap_Spec_isPullback R i A B j f0 f hf).flip
    ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩ ho

end StandardModularUniversalProjectiveCurve
end VasiuICM
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualStageTensorToFull_Spec_fpqc
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualStageScalarMap_Spec_isPullback
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualStageScalarMap_isOpenImmersion
