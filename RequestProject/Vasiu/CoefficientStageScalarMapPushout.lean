import RequestProject.Vasiu.CoefficientStageScalarMapExtension
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-! The SAME coherent scalar-stage extension is an actual ring pushout;
its Spec square is Cartesian, so open immersion persists on enlargement. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
namespace VasiuICM
variable {R0 R B C : Type u} [CommRing R0] [CommRing R] [Algebra R0 R]
  [CommRing B] [Algebra R0 B] [CommRing C] [Algebra R0 C]

theorem coefficientStage_scalar_isPushout
    {E D : Subalgebra R0 R} (hED : E ≤ D) :
    IsPushout
      (CommRingCat.ofHom (algebraMap E (E ⊗[R0] B)))
      (CommRingCat.ofHom (Subalgebra.inclusion hED).toRingHom)
      (CommRingCat.ofHom (coefficientStageMap (B := B) hED).toRingHom)
      (CommRingCat.ofHom (algebraMap D (D ⊗[R0] B))) := by
  have hcoeff : CommRingCat.ofHom (algebraMap R0 E) ≫
      CommRingCat.ofHom (Subalgebra.inclusion hED).toRingHom =
        CommRingCat.ofHom (algebraMap R0 D) := by
    ext r
    rfl
  have hright : CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : B →ₐ[R0] E ⊗[R0] B).toRingHom ≫
      CommRingCat.ofHom (coefficientStageMap (B := B) hED).toRingHom =
      CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : B →ₐ[R0] D ⊗[R0] B).toRingHom := by
    ext b
    rfl
  have hnat : CommRingCat.ofHom (Subalgebra.inclusion hED).toRingHom ≫
      CommRingCat.ofHom (algebraMap D (D ⊗[R0] B)) =
      CommRingCat.ofHom (algebraMap E (E ⊗[R0] B)) ≫
        CommRingCat.ofHom (coefficientStageMap (B := B) hED).toRingHom := by
    ext e
    rfl
  have hbig : IsPushout
      (CommRingCat.ofHom (algebraMap R0 E) ≫
        CommRingCat.ofHom (Subalgebra.inclusion hED).toRingHom)
      (CommRingCat.ofHom (algebraMap R0 B))
      (CommRingCat.ofHom (algebraMap D (D ⊗[R0] B)))
      (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : B →ₐ[R0] E ⊗[R0] B).toRingHom ≫
          CommRingCat.ofHom (coefficientStageMap (B := B) hED).toRingHom) := by
    rw [hcoeff,hright]
    exact CommRingCat.isPushout_tensorProduct R0 D B
  exact (hbig.of_left hnat (CommRingCat.isPushout_tensorProduct R0 E B)).flip

theorem coefficientStageScalarMapExtension_isPushout
    {E D : Subalgebra R0 R} (hED : E ≤ D)
    (f : E ⊗[R0] B →ₐ[E] E ⊗[R0] C) :
    IsPushout (CommRingCat.ofHom f.toRingHom)
      (CommRingCat.ofHom (coefficientStageMap (B := B) hED).toRingHom)
      (CommRingCat.ofHom (coefficientStageMap (B := C) hED).toRingHom)
      (CommRingCat.ofHom (coefficientStageScalarMapExtension hED f).toRingHom) := by
  have hf : CommRingCat.ofHom (algebraMap E (E ⊗[R0] B)) ≫
      CommRingCat.ofHom f.toRingHom =
      CommRingCat.ofHom (algebraMap E (E ⊗[R0] C)) := by
    ext e
    exact f.commutes e
  have hg : CommRingCat.ofHom (algebraMap D (D ⊗[R0] B)) ≫
      CommRingCat.ofHom (coefficientStageScalarMapExtension hED f).toRingHom =
      CommRingCat.ofHom (algebraMap D (D ⊗[R0] C)) := by
    ext d
    exact (coefficientStageScalarMapExtension hED f).commutes d
  have hnat : CommRingCat.ofHom f.toRingHom ≫
      CommRingCat.ofHom (coefficientStageMap (B := C) hED).toRingHom =
      CommRingCat.ofHom (coefficientStageMap (B := B) hED).toRingHom ≫
        CommRingCat.ofHom (coefficientStageScalarMapExtension hED f).toRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact DFunLike.congr_fun (coefficientStageScalarMapExtension_square hED f) x
  have hbig : IsPushout
      (CommRingCat.ofHom (algebraMap E (E ⊗[R0] B)) ≫ CommRingCat.ofHom f.toRingHom)
      (CommRingCat.ofHom (Subalgebra.inclusion hED).toRingHom)
      (CommRingCat.ofHom (coefficientStageMap (B := C) hED).toRingHom)
      (CommRingCat.ofHom (algebraMap D (D ⊗[R0] B)) ≫
        CommRingCat.ofHom (coefficientStageScalarMapExtension hED f).toRingHom) := by
    rw [hf,hg]
    exact coefficientStage_scalar_isPushout (B := C) hED
  exact hbig.of_left hnat (coefficientStage_scalar_isPushout (B := B) hED)

theorem coefficientStageScalarMapExtension_isOpenImmersion
    {E D : Subalgebra R0 R} (hED : E ≤ D)
    (f : E ⊗[R0] B →ₐ[E] E ⊗[R0] C)
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom f.toRingHom))] :
    IsOpenImmersion (Spec.map
      (CommRingCat.ofHom (coefficientStageScalarMapExtension hED f).toRingHom)) := by
  exact CategoryTheory.MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_SpecMap_of_isPushout _ _ _ _
      (coefficientStageScalarMapExtension_isPushout hED f)) inferInstance

end VasiuICM
#print axioms VasiuICM.coefficientStage_scalar_isPushout
#print axioms VasiuICM.coefficientStageScalarMapExtension_isPushout
#print axioms VasiuICM.coefficientStageScalarMapExtension_isOpenImmersion
