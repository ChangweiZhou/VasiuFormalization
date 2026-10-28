import RequestProject.Vasiu.CoefficientStageRightFlattenNaturality

/-! Four literal flattening isomorphisms transport an actual coefficient
pushout to the SAME coherently extended stage maps. No independent
intersection map or tensor-bijectivity premise is used in this transport. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace VasiuICM
variable {R0 R A B C P : Type u}
  [CommRing R0] [CommRing R] [Algebra R0 R]
  [CommRing A] [CommRing B] [CommRing C] [CommRing P]
  [Algebra R0 A] [Algebra R0 B] [Algebra R0 C] [Algebra R0 P]

theorem coefficientStage_square_flatten_isPushout
    (D : Subalgebra R0 R) (E : Subalgebra D R)
    (f : D ⊗[R0] A →ₐ[D] D ⊗[R0] B)
    (g : D ⊗[R0] A →ₐ[D] D ⊗[R0] C)
    (l : D ⊗[R0] B →ₐ[D] D ⊗[R0] P)
    (r : D ⊗[R0] C →ₐ[D] D ⊗[R0] P)
    (hp : IsPushout (tensorCoefficientRingMap D E f) (tensorCoefficientRingMap D E g)
      (tensorCoefficientRingMap D E l) (tensorCoefficientRingMap D E r)) :
    IsPushout
      (CommRingCat.ofHom (coefficientStageScalarMapExtension (le_flattenCoefficientStage D E) f).toRingHom)
      (CommRingCat.ofHom (coefficientStageScalarMapExtension (le_flattenCoefficientStage D E) g).toRingHom)
      (CommRingCat.ofHom (coefficientStageScalarMapExtension (le_flattenCoefficientStage D E) l).toRingHom)
      (CommRingCat.ofHom (coefficientStageScalarMapExtension (le_flattenCoefficientStage D E) r).toRingHom) := by
  exact hp.of_iso
    (coefficientStageRightFlattenIso D E A)
    (coefficientStageRightFlattenIso D E B)
    (coefficientStageRightFlattenIso D E C)
    (coefficientStageRightFlattenIso D E P)
    (coefficientStageRightFlattenIso_naturality D E f)
    (coefficientStageRightFlattenIso_naturality D E g)
    (coefficientStageRightFlattenIso_naturality D E l)
    (coefficientStageRightFlattenIso_naturality D E r)

end VasiuICM
#print axioms VasiuICM.coefficientStage_square_flatten_isPushout
