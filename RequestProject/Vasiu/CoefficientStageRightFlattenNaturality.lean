import RequestProject.Vasiu.CoefficientStageRightFlattenIso

/-! The canonical flattening intertwines the SAME chosen map, not merely
some isomorphism of its source and target rings. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits TensorProduct
namespace VasiuICM
/-- The canonical right generator is unchanged by right coefficient extension. -/
theorem tensorCoefficientRingMap_right_generator
    (K L X Y : Type u) [CommRing K] [CommRing L] [Algebra K L]
    [CommRing X] [Algebra K X] [CommRing Y] [Algebra K Y]
    (f : X →ₐ[K] Y) :
    CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : L →ₐ[K] X ⊗[K] L).toRingHom ≫
      tensorCoefficientRingMap K L f = CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : L →ₐ[K] Y ⊗[K] L).toRingHom := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro l
  change f 1 ⊗ₜ[K] l = (1 : Y) ⊗ₜ[K] l
  rw [map_one]

/-- Scalar commutation as an exact categorical square, without recursive ext. -/
theorem algHom_scalar_CommRingCat_square
    (K X Y : Type u) [CommRing K] [CommRing X] [CommRing Y]
    [Algebra K X] [Algebra K Y] (f : X →ₐ[K] Y) :
    CommRingCat.ofHom (algebraMap K X) ≫ CommRingCat.ofHom f.toRingHom =
      CommRingCat.ofHom (algebraMap K Y) := by
  apply CommRingCat.hom_ext
  exact f.comp_algebraMap

variable {R0 R : Type u} [CommRing R0] [CommRing R] [Algebra R0 R]
variable (E : Subalgebra R0 R) (T : Subalgebra E R)
variable {B C : Type u} [CommRing B] [Algebra R0 B] [CommRing C] [Algebra R0 C]

theorem coefficientStageRightFlattenIso_naturality_left
    (f : E ⊗[R0] B →ₐ[E] E ⊗[R0] C) :
    tensorCoefficientLeft E T (E ⊗[R0] B) ≫
      (tensorCoefficientRingMap E T f ≫ (coefficientStageRightFlattenIso E T C).hom) =
    tensorCoefficientLeft E T (E ⊗[R0] B) ≫
      ((coefficientStageRightFlattenIso E T B).hom ≫ CommRingCat.ofHom
        (coefficientStageScalarMapExtension (le_flattenCoefficientStage E T) f).toRingHom) := by
  let g := coefficientStageScalarMapExtension (le_flattenCoefficientStage E T) f
  have hnat : CommRingCat.ofHom f.toRingHom ≫
      CommRingCat.ofHom (coefficientStageMap (B := C) (le_flattenCoefficientStage E T)).toRingHom =
      CommRingCat.ofHom (coefficientStageMap (B := B) (le_flattenCoefficientStage E T)).toRingHom ≫
        CommRingCat.ofHom g.toRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact DFunLike.congr_fun
      (coefficientStageScalarMapExtension_square (le_flattenCoefficientStage E T) f) x
  calc
    _ = (CommRingCat.ofHom f.toRingHom ≫ tensorCoefficientLeft E T (E ⊗[R0] C)) ≫
        (coefficientStageRightFlattenIso E T C).hom := by
      rw [← Category.assoc, ← tensorCoefficientRingMap_naturality]
    _ = CommRingCat.ofHom f.toRingHom ≫
        CommRingCat.ofHom (coefficientStageMap (B := C) (le_flattenCoefficientStage E T)).toRingHom := by
      rw [Category.assoc, coefficientStageRightFlattenIso_left]
    _ = CommRingCat.ofHom (coefficientStageMap (B := B) (le_flattenCoefficientStage E T)).toRingHom ≫
        CommRingCat.ofHom g.toRingHom := hnat
    _ = tensorCoefficientLeft E T (E ⊗[R0] B) ≫
        ((coefficientStageRightFlattenIso E T B).hom ≫ CommRingCat.ofHom g.toRingHom) := by
      rw [← Category.assoc, coefficientStageRightFlattenIso_left]

theorem coefficientStageRightFlattenIso_naturality_right
    (f : E ⊗[R0] B →ₐ[E] E ⊗[R0] C) :
    CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : T →ₐ[E] (E ⊗[R0] B) ⊗[E] T).toRingHom ≫
      (tensorCoefficientRingMap E T f ≫ (coefficientStageRightFlattenIso E T C).hom) =
    CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : T →ₐ[E] (E ⊗[R0] B) ⊗[E] T).toRingHom ≫
      ((coefficientStageRightFlattenIso E T B).hom ≫ CommRingCat.ofHom
        (coefficientStageScalarMapExtension (le_flattenCoefficientStage E T) f).toRingHom) := by
  let g := coefficientStageScalarMapExtension (le_flattenCoefficientStage E T) f
  have hr := tensorCoefficientRingMap_right_generator E T (E ⊗[R0] B) (E ⊗[R0] C) f
  have hg := algHom_scalar_CommRingCat_square (flattenCoefficientStage E T)
    ((flattenCoefficientStage E T) ⊗[R0] B)
    ((flattenCoefficientStage E T) ⊗[R0] C) g
  rw [← Category.assoc,hr,coefficientStageRightFlattenIso_right,
    ← Category.assoc,coefficientStageRightFlattenIso_right]
  exact hg.symm

theorem coefficientStageRightFlattenIso_naturality
    (f : E ⊗[R0] B →ₐ[E] E ⊗[R0] C) :
    tensorCoefficientRingMap E T f ≫ (coefficientStageRightFlattenIso E T C).hom =
      (coefficientStageRightFlattenIso E T B).hom ≫
        CommRingCat.ofHom
          (coefficientStageScalarMapExtension (le_flattenCoefficientStage E T) f).toRingHom := by
  apply (CommRingCat.isPushout_tensorProduct E (E ⊗[R0] B) T).hom_ext
  · exact coefficientStageRightFlattenIso_naturality_left E T f
  · exact coefficientStageRightFlattenIso_naturality_right E T f

end VasiuICM
#print axioms VasiuICM.coefficientStageRightFlattenIso_naturality_left
#print axioms VasiuICM.coefficientStageRightFlattenIso_naturality_right
#print axioms VasiuICM.coefficientStageRightFlattenIso_naturality
