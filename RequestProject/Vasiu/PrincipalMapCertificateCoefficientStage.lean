import RequestProject.Vasiu.PrincipalMapCertificatePushout
import RequestProject.Vasiu.CoefficientStageScalarMapPushout
import RequestProject.Vasiu.CoefficientStageRightFlattenNaturality

/-! Literal denominator-preserving certificate transport on the SAME
coherent stage map, including the constructed right-nested flattening. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits TensorProduct
namespace VasiuICM
variable {R0 R B C : Type u} [CommRing R0] [CommRing R] [Algebra R0 R]
  [CommRing B] [Algebra R0 B] [CommRing C] [Algebra R0 C]

theorem coefficientStageScalarMapExtension_principalCertificate
    {E D : Subalgebra R0 R} (hED : E ≤ D)
    (f : E ⊗[R0] B →ₐ[E] E ⊗[R0] C) (b : E ⊗[R0] B)
    (hb : PrincipalMapCertificate f.toRingHom b) :
    PrincipalMapCertificate (coefficientStageScalarMapExtension hED f).toRingHom
      (coefficientStageMap hED b) :=
  principalMapCertificate_of_isPushout f.toRingHom (coefficientStageMap hED).toRingHom
    (coefficientStageMap hED).toRingHom (coefficientStageScalarMapExtension hED f).toRingHom
    (coefficientStageScalarMapExtension_isPushout hED f) b hb

theorem coefficientStageRightFlatten_isPushout
    (E : Subalgebra R0 R) (T : Subalgebra E R)
    (f : E ⊗[R0] B →ₐ[E] E ⊗[R0] C) :
    IsPushout (tensorCoefficientRingMap E T f)
      (coefficientStageRightFlattenIso E T B).hom
      (coefficientStageRightFlattenIso E T C).hom
      (CommRingCat.ofHom
        (coefficientStageScalarMapExtension (le_flattenCoefficientStage E T) f).toRingHom) :=
  IsPushout.of_vert_isIso ⟨coefficientStageRightFlattenIso_naturality E T f⟩

theorem coefficientStageRightFlatten_principalCertificate
    (E : Subalgebra R0 R) (T : Subalgebra E R)
    (f : E ⊗[R0] B →ₐ[E] E ⊗[R0] C) (b : E ⊗[R0] B)
    (hb : PrincipalMapCertificate (tensorCoefficientRingMap E T f).hom (b ⊗ₜ[E] (1 : T))) :
    PrincipalMapCertificate
      (coefficientStageScalarMapExtension (le_flattenCoefficientStage E T) f).toRingHom
      (coefficientStageMap (le_flattenCoefficientStage E T) b) := by
  have hh := principalMapCertificate_of_isPushout (tensorCoefficientRingMap E T f).hom
    (coefficientStageRightFlattenIso E T B).hom.hom
    (coefficientStageRightFlattenIso E T C).hom.hom
    (coefficientStageScalarMapExtension (le_flattenCoefficientStage E T) f).toRingHom
    (coefficientStageRightFlatten_isPushout E T f) (b ⊗ₜ[E] (1 : T)) hb
  have hden : (coefficientStageRightFlattenIso E T B).hom.hom (b ⊗ₜ[E] (1 : T)) =
      coefficientStageMap (le_flattenCoefficientStage E T) b :=
    congrArg (fun k : CommRingCat.of (E ⊗[R0] B) ⟶
      CommRingCat.of ((flattenCoefficientStage E T) ⊗[R0] B) => k.hom b)
      (coefficientStageRightFlattenIso_left E T B)
  rw [hden] at hh
  exact hh

end VasiuICM
#print axioms VasiuICM.coefficientStageScalarMapExtension_principalCertificate
#print axioms VasiuICM.coefficientStageRightFlatten_isPushout
#print axioms VasiuICM.coefficientStageRightFlatten_principalCertificate
