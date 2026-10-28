import RequestProject.Vasiu.TensorCoefficientPushoutSquare
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-! Open immersions survive the SAME actual right tensor coefficient map,
by the constructed affine Cartesian square. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

theorem tensorCoefficientRingMap_isOpenImmersion
    (f : A →ₐ[R] B) [IsOpenImmersion (Spec.map (CommRingCat.ofHom f.toRingHom))] :
    IsOpenImmersion (Spec.map (tensorCoefficientRingMap R S f)) := by
  exact CategoryTheory.MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_SpecMap_of_isPushout _ _ _ _ (tensorCoefficientRingMap_isPushout R S f))
    inferInstance

end VasiuICM
#print axioms VasiuICM.tensorCoefficientRingMap_isOpenImmersion
